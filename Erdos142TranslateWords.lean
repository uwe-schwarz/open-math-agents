import Erdos142DirectionSupport
import Erdos142SparseExtraction

/-! Ordinary progressions in an interval covered by equally spaced
translates have a signed progression representation in at most k−1 of
a bounded list of translates. The two initial color coordinates are
removed by subtracting their unique affine interpolation. -/
namespace Erdos142TranslateWords
open Finset Erdos142General Erdos142DirectionSupport
open scoped Classical

/-- An oriented integer progression specified by its first two sites. -/
def site (p : ℤ×ℤ) (j : ℕ) : ℤ := p.1+(j:ℤ)*(p.2-p.1)

/-- Includes both orientations and the constant progressions. -/
def lines (k : ℕ) (A : Finset ℤ) : Finset (ℤ×ℤ) :=
  (A ×ˢ A).filter fun p => ∀j∈range k, site p j∈A

/-- Translate a set by each index in a signed finite list. -/
def stack (A : Finset ℤ) (t : ℤ) (I : Finset ℤ) : Finset ℤ :=
  I.biUnion fun i=>A.image (fun x=>x+i*t)

def indices (m : ℕ) : Finset ℤ := (range m).image Nat.cast

abbrev Word (s m : ℕ) := Fin (s+2)→Fin m
def first (s : ℕ) : Fin (s+2) := ⟨0,by omega⟩
def second (s : ℕ) : Fin (s+2) := ⟨1,by omega⟩

/-- Residual after forcing the first two color coordinates to vanish. -/
def residue {s m : ℕ} (w : Word s m) (j : Fin (s+2)) : ℤ :=
  (w j).val-(w (first s)).val-(j.val:ℤ)*((w (second s)).val-(w (first s)).val)

def colors {s m : ℕ} (w : Word s m) := univ.image (residue w)

theorem colors_card {s m : ℕ} (w : Word s m) : (colors w).card ≤ s+1 := by
  classical
  have z₀ : residue w (first s)=0 := by simp [residue,first]
  have z₁ : residue w (second s)=0 := by simp [residue,second]
  have neq : first s≠second s := by intro eqn; have := congrArg Fin.val eqn; simp [first,second] at this
  have same : colors w=(univ.erase (second s)).image (residue w) := by
    apply Subset.antisymm _ (image_subset_image (subset_univ _))
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    by_cases eqn : j=second s
    · exact mem_image.mpr ⟨first s,mem_erase.mpr ⟨neq,mem_univ _⟩,by rw [eqn,z₀,z₁]⟩
    · exact mem_image.mpr ⟨j,mem_erase.mpr ⟨eqn,mem_univ _⟩,rfl⟩
  rw [same]
  exact card_image_le.trans (by simp)

theorem colors_range {s m : ℕ} (w : Word s m) {z : ℤ} (hz : z∈colors w) :
    -(s+2:ℕ)*(m:ℤ)≤z ∧ z≤(s+2:ℕ)*(m:ℤ) := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  let a : ℤ := (w (first s)).val
  let b : ℤ := (w (second s)).val
  let c : ℤ := (w j).val
  have bounds (u : Fin (s+2)) : (0:ℤ)≤(w u).val ∧ ((w u).val:ℤ) < m := by
    exact ⟨by positivity,by exact_mod_cast (w u).isLt⟩
  obtain ⟨al,ah⟩ := bounds (first s)
  obtain ⟨bl,bh⟩ := bounds (second s)
  obtain ⟨cl,ch⟩ := bounds j
  have jn : (0:ℤ)≤j.val := by positivity
  have jh : (j.val:ℤ)+1≤(s:ℤ)+2 := by omega
  change -(↑(s+2):ℤ)*(m:ℤ)≤c-a-(j.val:ℤ)*(b-a) ∧
    c-a-(j.val:ℤ)*(b-a)≤(↑(s+2):ℤ)*(m:ℤ)
  dsimp only [a,b,c]
  push_cast
  constructor <;> nlinarith only [al,ah,bl,bh,cl,ch,jn,jh,
    mul_nonneg jn al,mul_nonneg jn bl,
    mul_le_mul_of_nonneg_left bh.le jn,mul_le_mul_of_nonneg_left ah.le jn,
    mul_le_mul_of_nonneg_right jh (Int.natCast_nonneg m)]

/-- All available colors representing one prescribed site in the stack. -/
def choices (A : Finset ℤ) (t : ℤ) (m : ℕ) (z : ℤ) : Finset (Fin m) :=
  univ.filter fun i=>z-(i.val:ℤ)*t∈A

/-- Count all color-word representations of every signed line in P.
Once a word has been fixed, the associated normalized line recovers
the original. In particular, multiplicities cost no extra factor. -/
theorem weighted_count (s m : ℕ) (A : Finset ℤ) (t : ℤ) (P : Finset (ℤ×ℤ)) :
    (∑p∈P,∏j : Fin (s+2),(choices A t m (site p j.val)).card) ≤
      ∑w : Word s m,(lines (s+2) (stack A t (colors w))).card := by
  classical
  let words (p : ℤ×ℤ) := Fintype.piFinset (fun j : Fin (s+2)=>choices A t m (site p j.val))
  let restore (w : Word s m) (q : ℤ×ℤ) : ℤ×ℤ :=
    (q.1+(w (first s)).val*t,q.2+(w (second s)).val*t)
  have per (w : Word s m) : (P.filter (fun p=>w∈words p)).card≤
      (lines (s+2) (stack A t (colors w))).card := by
    have sub : P.filter (fun p=>w∈words p)⊆(lines (s+2) (stack A t (colors w))).image (restore w) := by
      intro p hp
      have good (j : Fin (s+2)) := (mem_filter.mp (Fintype.mem_piFinset.mp (mem_filter.mp hp).2 j)).2
      let q : ℤ×ℤ := (p.1-(w (first s)).val*t,p.2-(w (second s)).val*t)
      have row (j : Fin (s+2)) : site q j.val∈stack A t (colors w) := by
        refine mem_biUnion.mpr ⟨residue w j,mem_image.mpr ⟨j,mem_univ _,rfl⟩,mem_image.mpr ⟨_,good j,?_⟩⟩
        dsimp [site,q,residue]; ring
      have q0 : q.1∈stack A t (colors w) := by simpa [first,site] using row (first s)
      have q1 : q.2∈stack A t (colors w) := by simpa [second,site] using row (second s)
      refine mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_product.mpr ⟨q0,q1⟩,?_⟩,?_⟩
      · intro j hj; exact row ⟨j,mem_range.mp hj⟩
      · simp [restore,q]
    exact (card_le_card sub).trans card_image_le
  calc
    _ = ∑p∈P,(words p).card := sum_congr rfl (fun p _=>(Fintype.card_piFinset _).symm)
    _ = ∑p∈P,∑w : Word s m,if w∈words p then 1 else 0 := by simp
    _ = ∑w : Word s m,(P.filter fun p=>w∈words p).card := by rw [sum_comm]; simp
    _ ≤ _ := sum_le_sum (fun w _=>per w)

/-- At least one color choice exists for each covered site. -/
theorem count (s m : ℕ) (A : Finset ℤ) (t : ℤ) :
    (lines (s+2) (stack A t (indices m))).card ≤
      ∑w : Word s m,(lines (s+2) (stack A t (colors w))).card := by
  classical
  let P := lines (s+2) (stack A t (indices m))
  have one (p) (hp : p∈P) (j : Fin (s+2)) : 0<(choices A t m (site p j.val)).card := by
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp ((mem_filter.mp hp).2 j.val (mem_range.mpr j.isLt))
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨x,hx,eqn⟩ := mem_image.mp hx
    refine card_pos.mpr ⟨⟨u,mem_range.mp hu⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [←eqn]; simpa using hx
  have lower := sum_le_sum (s:=P) (fun p hp=>Nat.succ_le_of_lt
    (Finset.prod_pos (s:=univ) (fun j _=>one p hp j)))
  apply le_trans _ (weighted_count s m A t P)
  simpa [P] using lower

/-- The actual interval count is bounded by its oriented integer image. -/
theorem interval_count {k N : ℕ} (hk : 2≤k) (B : Finset ℕ) (S : Finset ℤ)
    (inside : ∀x∈B,(x:ℤ)∈S) :
    (progressions k N B).card≤(lines k S).card := by
  classical
  let f (p : ℕ×ℕ) : ℤ×ℤ := (p.1,(p.1+p.2:ℕ))
  have inj : Set.InjOn f (↑(progressions k N B) : Set (ℕ×ℕ)) := by
    intro p _ q _ eqn
    have e := congrArg Prod.fst eqn
    have d := congrArg Prod.snd eqn
    simp only [f,Nat.cast_inj] at e d
    exact Prod.ext e (by omega)
  rw [←Finset.card_image_of_injOn inj]
  apply card_le_card
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  have h := (mem_filter.mp hp).2.2
  have good (j : ℕ) (hj : j<k) : site (f p) j∈S := by
    convert inside _ (h j (mem_range.mpr hj)) using 1
    dsimp only [site,f]; push_cast; ring
  exact mem_filter.mpr ⟨mem_product.mpr ⟨by simpa [site] using good 0 (by omega),
    by simpa [site] using good 1 (by omega)⟩, fun j hj=>good j (mem_range.mp hj)⟩

/-- Finite supersaturation on one of the reduced color words. The
parameter D enters through the independently available sparse extraction
bound on B, at the original interval extremum. -/
theorem large_word {s m N D T : ℕ} (Dpos : 0<D) (A : Finset ℤ) (t : ℤ)
    (B : Finset ℕ) (fit : B⊆range N) (inside : ∀x∈B,(x:ℤ)∈stack A t (indices m))
    (room : m^(s+2)*T≤D*B.card)
    (large : 128*D*r (s+2) N < 7*B.card*r (s+2) D) :
    ∃w : Word s m, T < (lines (s+2) (stack A t (colors w))).card := by
  classical
  by_contra! bounded
  have upper := (interval_count (N:=N) (by omega : 2 ≤ s+2) B _ inside).trans (count s m A t)
  have nlines := sum_le_sum (s:=(univ : Finset (Word s m))) (fun w _=>bounded w)
  have budget : (progressions (s+2) N B).card≤D*B.card := by
    apply upper.trans (nlines.trans ?_)
    simpa [Fintype.card_fun,Word] using room
  obtain ⟨W,sub,cap,sz⟩ := Erdos142SparseExtraction.extract (by omega) Dpos B fit budget
  exact large.not_ge (sz.trans (Nat.mul_le_mul_left _ (le_r (sub.trans fit) cap)))

/-- Positive-step progressions in integer coordinates. -/
def positive (k : ℕ) (S : Finset ℤ) := (lines k S).filter fun p=>p.1<p.2

private def reverseLine (s : ℕ) (p : ℤ×ℤ) : ℤ×ℤ := (site p (s+1),site p s)

private theorem reverse_site (s : ℕ) (p : ℤ×ℤ) {j : ℕ} (hj : j ≤ s+1) :
    site (reverseLine s p) j=site p (s+1-j) := by
  dsimp [site,reverseLine]
  rw [Nat.cast_sub hj]
  push_cast
  ring

/-- Passing from signed lines to actual positive differences costs
exactly the two orientations and at most one constant per site. -/
theorem signed_count (s : ℕ) (S : Finset ℤ) :
    (lines (s+2) S).card≤2*(positive (s+2) S).card+S.card := by
  classical
  let U := positive (s+2) S
  let rev := reverseLine s
  have sub : lines (s+2) S⊆(U∪U.image rev)∪S.image (fun x=>(x,x)) := by
    intro p hp
    have terms := (mem_filter.mp hp).2
    rcases lt_trichotomy p.1 p.2 with up|eqn|down
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,up⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨p.1,(mem_product.mp (mem_filter.mp hp).1).1,
        Prod.ext rfl eqn⟩)
    · have row {j : ℕ} (hj : j<s+2) : site (rev p) j∈S := by
        rw [show site (rev p) j=site p (s+1-j) from reverse_site s p (by omega)]
        exact terms _ (mem_range.mpr (by omega))
      have incr : (rev p).1<(rev p).2 := by
        dsimp [rev,reverseLine,site]; nlinarith
      have can : rev p∈U := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨by simpa [site] using row (j:=0) (by omega),by simpa [site] using row (j:=1) (by omega)⟩,
        fun j hj=>row (mem_range.mp hj)⟩,incr⟩
      have inv : rev (rev p)=p := by
        apply Prod.ext
        · change site (reverseLine s p) (s+1)=p.1
          rw [reverse_site s p le_rfl]; simp [site]
        · change site (reverseLine s p) s=p.2
          rw [reverse_site s p (by omega)]; simp [site]
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨rev p,can,inv⟩))
  have one := card_union_le U (U.image rev)
  have two := card_union_le (U∪U.image rev) (S.image (fun x=>(x,x)))
  have flip := card_image_le (f:=rev) (s:=U)
  have diag := card_image_le (f:=fun x=>(x,x)) (s:=S)
  have all := card_le_card sub
  change (lines (s+2) S).card≤2*U.card+S.card
  omega

def row (A : Finset ℤ) (t : ℤ) (i : ℕ) := A.image (fun x=>x+(i:ℤ)*t)
def tower (A : Finset ℤ) (t : ℤ) (m : ℕ) := (range m).biUnion (row A t)
def collisions (A : Finset ℤ) (t : ℤ) (m : ℕ) :=
  ∑j∈range m,∑i∈range j,((row A t i)∩row A t j).card

theorem tower_eq (A : Finset ℤ) (t : ℤ) (m : ℕ) : tower A t m=stack A t (indices m) := by
  ext z
  simp [tower,stack,indices,row]

/-- The first two inclusion-exclusion terms remain valid after arbitrary
deletions from the source. -/
theorem tower_lower (A : Finset ℤ) (t : ℤ) (m : ℕ) :
    m*A.card≤(tower A t m).card+collisions A t m := by
  classical
  induction m with
  | zero => simp [tower,collisions]
  | succ m ih =>
    have extn : tower A t (m+1)=tower A t m∪row A t m := by
      simp [tower,range_add_one,union_comm]
    have sub : tower A t m ∩ row A t m ⊆
        (range m).biUnion (fun i=>row A t i∩row A t m) := by
      intro x hx
      obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp (mem_inter.mp hx).1
      exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hx',(mem_inter.mp hx).2⟩⟩
    have cross := (card_le_card sub).trans card_biUnion_le
    have size : (row A t m).card=A.card := card_image_of_injective _ (add_left_injective _)
    have both := card_union_add_card_inter (tower A t m) (row A t m)
    rw [size,←extn] at both
    rw [Nat.succ_mul,show collisions A t (m+1)=_ from sum_range_succ ..]
    change m*A.card+A.card ≤ (tower A t (m+1)).card+
      (collisions A t m+∑i∈range m,(row A t i∩row A t m).card)
    omega

private theorem pair_collisions (A bases : Finset ℤ) {i j : ℕ} (lt : i<j) :
    (∑t∈bases,(row A t i∩row A t j).card)≤A.card^2 := by
  classical
  let S := bases.sigma (fun t=>row A t i∩row A t j)
  let code (v : Sigma (fun _:ℤ=>ℤ)) := (v.2-(i:ℤ)*v.1,v.2-(j:ℤ)*v.1)
  have inj : Set.InjOn code (↑S : Set (Sigma (fun _:ℤ=>ℤ))) := by
    rintro ⟨u,x⟩ hu ⟨v,y⟩ hv same
    have h₁ := congrArg Prod.fst same
    have h₂ := congrArg Prod.snd same
    dsimp only [code] at h₁ h₂
    have eqn : ((j:ℤ)-i)*(u-v)=0 := by linarith only [h₁,h₂]
    have e : u=v := by rcases mul_eq_zero.mp eqn with h|h <;> omega
    subst v
    have : x=y := by linarith
    subst y
    rfl
  have sub : S.image code⊆A ×ˢ A := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,hy⟩ := mem_inter.mp (mem_sigma.mp hv).2
    obtain ⟨x,hx,px⟩ := mem_image.mp hx
    obtain ⟨y,hy,py⟩ := mem_image.mp hy
    exact mem_product.mpr ⟨(by dsimp [code]; rw [←px]; simpa using hx),
      (by dsimp [code]; rw [←py]; simpa using hy)⟩
  have n := card_le_card sub
  rw [card_image_of_injOn inj,card_product] at n
  simpa [S,card_sigma,pow_two] using n

/-- At most 4m|A| possible bases can have enough pair collisions to
spoil the union after deleting one quarter of the source. The estimate is
uniform in the chosen finite set of candidate bases. -/
theorem bad_bases (A bases : Finset ℤ) (m : ℕ) (hm : 0 < m) (ha : 0<A.card) :
    (bases.filter fun t => m*A.card<4*collisions A t m).card≤4*m*A.card := by
  classical
  let bad := bases.filter fun t=>m*A.card<4*collisions A t m
  have spend : (∑t∈bases,collisions A t m) ≤ m*m*A.card^2 := calc
    _ = ∑j∈range m, ∑i∈range j,∑t∈bases,(row A t i∩row A t j).card := by
      unfold collisions
      rw [sum_comm]
      exact sum_congr rfl (fun j _=>sum_comm)
    _ ≤ ∑j∈range m,∑_i∈range j,A.card^2 := sum_le_sum (fun j _=>sum_le_sum (fun i hi=>
      pair_collisions A bases (mem_range.mp hi)))
    _ ≤ ∑_j∈range m,m*A.card^2 := sum_le_sum (fun j hj=>by
      simpa using Nat.mul_le_mul_right (A.card^2) (mem_range.mp hj).le)
    _ = _ := by simp [mul_assoc]
  have low := sum_le_sum (s:=bad) (fun t ht=>(mem_filter.mp ht).2.le)
  have sub := sum_le_sum_of_subset_of_nonneg (f:=fun t=>collisions A t m) (show bad⊆bases from filter_subset _ bases)
    (fun _ _ _=>Nat.zero_le _)
  change (∑t∈bad,collisions A t m)≤_ at sub
  simp only [sum_const,nsmul_eq_mul,←mul_sum,Nat.cast_id] at low
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hm ha)
  change bad.card*(m*A.card)≤(4*m*A.card)*(m*A.card)
  calc
    _ ≤ 4*(∑t∈bad,collisions A t m) := low
    _ ≤ 4*(m*m*A.card^2) := Nat.mul_le_mul_left _ (sub.trans spend)
    _ = _ := by ring

theorem stack_mono {A B : Finset ℤ} (h : A⊆B) (t : ℤ) (I : Finset ℤ) :
    stack A t I⊆stack B t I := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,hi,image_subset_image h hx⟩

theorem collisions_mono {A B : Finset ℤ} (h : A⊆B) (t : ℤ) (m : ℕ) :
    collisions A t m≤collisions B t m := sum_le_sum (fun _ _=>sum_le_sum
      (fun _ _=>card_le_card (inter_subset_inter (image_subset_image h) (image_subset_image h))))

theorem positive_mono {A B : Finset ℤ} (h : A⊆B) (k : ℕ) : positive k A⊆positive k B := by
  intro p hp
  obtain ⟨hp,up⟩ := mem_filter.mp hp
  obtain ⟨pair,rows⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h (mem_product.mp pair).1,
    h (mem_product.mp pair).2⟩,fun j hj=>h (rows j hj)⟩,up⟩

private theorem stack_size (A : Finset ℤ) (t : ℤ) (I : Finset ℤ) :
    (stack A t I).card≤I.card*A.card := by
  apply card_biUnion_le.trans
  simpa using (sum_le_sum (s:=I) (fun i _=>card_image_le (s:=A) (f:=fun x=>x+i*t)))

/-- Some fixed word retains many actual nonconstant progressions after
every sufficiently small erasure of source sites, once the initial tower
lies in an integer interval, has few collisions and exceeds the sharp
finite sparse extraction threshold. -/
theorem robust {s m N D C h : ℕ} (Dpos : 0<D) (A : Finset ℤ) (t : ℤ)
    (fits : ∀z∈tower A t m,0≤z ∧ z<(N:ℤ)) (good : 4*collisions A t m ≤ m*A.card)
    (eraseBudget : 4*m^(s+2)*h≤A.card)
    (edgeBudget : 2*m^(s+2)*((2*C+(s+1))*A.card)≤D*(m*A.card))
    (large : 256*D*r (s+2) N < 7*(m*A.card)*r (s+2) D) :
    ∃w : Word s m, ∀F : Finset ℤ,F.card≤h →
      C*A.card<(positive (s+2) (stack (A\F) t (colors w))).card := by
  classical
  by_contra! all
  choose F small sparse using all
  let cut := univ.biUnion F
  let A' := A\cut
  let W := tower A' t m
  let B := W.image Int.toNat
  have sub : A'⊆A := sdiff_subset
  have wc : W⊆tower A t m := by
    rw [tower_eq (A:=A)]
    change tower A' t m⊆_
    rw [tower_eq]
    exact stack_mono sub _ _
  have bounds (z) (hz : z∈W) := fits z (wc hz)
  have fit : B⊆range N := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have := bounds z hz
    exact mem_range.mpr (by omega)
  have bsize : B.card=W.card := by
    apply card_image_of_injOn
    intro x hx y hy eqn
    have := (bounds x hx).1
    have := (bounds y hy).1
    omega
  have contains : ∀x∈B,(x:ℤ)∈stack A' t (indices m) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [Int.toNat_of_nonneg (bounds z hz).1]
    simpa only [W,tower_eq] using hz
  have cutSize : cut.card ≤ m^(s+2)*h := by
    apply card_biUnion_le.trans
    simpa [Word,Fintype.card_fun] using sum_le_sum (s:=(univ:Finset (Word s m))) (fun w _=>small w)
  have saved : 3*A.card≤4*A'.card := by
    have := card_le_card_sdiff_add_card (s:=A) (t:=cut)
    change A.card≤A'.card+cut.card at this
    nlinarith only [this,cutSize,eraseBudget]
  have boundSize : m*A.card≤2*B.card := by
    have mass := Nat.mul_le_mul_left m saved
    have lo := tower_lower A' t m
    have col := collisions_mono sub t m
    change m*A'.card≤W.card+collisions A' t m at lo
    rw [bsize]
    nlinarith only [mass,lo,good,col]
  let T := (2*C+(s+1))*A.card
  have room : m^(s+2)*T≤D*B.card := by
    have h1 := Nat.mul_le_mul_left D boundSize
    dsimp [T]; nlinarith only [h1,edgeBudget]
  have big : 128*D*r (s+2) N < 7*B.card*r (s+2) D := by
    have h1 := Nat.mul_le_mul_right (r (s+2) D) boundSize
    nlinarith only [h1,large]
  obtain ⟨w,e⟩ := large_word Dpos A' t B fit contains room big
  let S := stack A' t (colors w)
  have smaller : A'⊆A\F w := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun bad=>
      (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨w,mem_univ _,bad⟩)⟩
  have inc : S⊆stack (A\F w) t (colors w) := stack_mono smaller _ _
  have count := (card_le_card (positive_mono inc (s+2))).trans (sparse w)
  have size : S.card≤(s+1)*A.card :=
    (stack_size A' t (colors w)).trans (Nat.mul_le_mul (colors_card w) (card_le_card sub))
  have fin := signed_count s S
  change T<(lines (s+2) S).card at e
  dsimp only [T] at e
  nlinarith only [e,count,size,fin]

end Erdos142TranslateWords
