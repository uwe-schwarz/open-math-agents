import Erdos142GuardDensity
import Erdos142FoldTransfer
import Erdos142OrbitIndependence

/-! Mixed piecewise-affine charts and the shapes of projected progressions. -/
noncomputable section
namespace Erdos142ChartShapes
open Finset Erdos142General
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type*}

/-- The parameter s is the inverse slope of the affine chart. -/
def chart (s t : ι→ZMod p) (i : ι) (x : ZMod p) := (s i)⁻¹*x+t i

/-- Differences of the three chart images at x,y,2y−x. -/
def diffs (s t : ι→ZMod p) (I : ι×ι×ι) (z : ZMod p×ZMod p) : ZMod p×ZMod p :=
  (chart s t I.2.1 z.2-chart s t I.1 z.1,
   chart s t I.2.2 (2*z.2-z.1)-chart s t I.1 z.1)

/-- Distinct charts at the first two sites give a bijection from all
midpoint triples onto all ordered pairs of differences, provided that
the inverse slopes have no nontrivial midpoint. -/
theorem diffs_bijective (s t : ι→ZMod p) (nonzero : ∀i,s i≠0)
    (sep : ∀i j l,s i+s l=s j+s j→s i=s j)
    (i j l : ι) (ne : s i≠s j) : Function.Bijective (diffs s t (i,j,l)) := by
  let a := (s i)⁻¹
  let b := (s j)⁻¹
  let c := (s l)⁻¹
  have det : b*(a+c)-2*a*c≠0 := by
    intro zero
    apply ne (sep i j l _)
    dsimp [a,b,c] at zero
    field_simp [nonzero] at zero
    linear_combination zero
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change b*y+t j-(a*x+t i)=b*v+t j-(a*u+t i) at h₁
  change c*(2*y-x)+t l-(a*x+t i)=c*(2*v-u)+t l-(a*u+t i) at h₂
  apply Prod.ext
  · apply mul_left_cancel₀ det
    linear_combination 2*c*h₁-b*h₂
  · apply mul_left_cancel₀ det
    linear_combination (a+c)*h₁-a*h₂

/-- In a fixed mixed chart each prescribed pair of differences can occur
only once. Summing this over charts also allows the choice of chart to be
an arbitrary function of the site. -/
theorem mixed_bound [Fintype ι] (s t : ι→ZMod p) (nonzero : ∀i,s i≠0)
    (sep : ∀i j l,s i+s l=s j+s j→s i=s j)
    (c : ZMod p→ι) (E : Finset (ZMod p×ZMod p)) :
    (univ.filter (fun z:ZMod p×ZMod p=>s (c z.1)≠s (c z.2) ∧
      diffs s t (c z.1,c z.2,c (2*z.2-z.1)) z∈E)).card≤Fintype.card ι^3*E.card := by
  let B (I:ι×ι×ι) := univ.filter (fun z:ZMod p×ZMod p=>s I.1≠s I.2.1 ∧ diffs s t I z∈E)
  have one (I:ι×ι×ι) : (B I).card≤E.card := by
    obtain ⟨i,j,l⟩ := I
    by_cases eq : s i=s j
    · simp [B,eq]
    · apply card_le_card_of_injOn (diffs s t (i,j,l)) (fun z hz=>(mem_filter.mp hz).2.2)
      exact (diffs_bijective s t nonzero sep i j l eq).injective.injOn
  calc
    _ ≤ (univ.biUnion B).card := by
      apply card_le_card
      intro z h
      exact mem_biUnion.mpr ⟨(c z.1,c z.2,c (2*z.2-z.1)),mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩
    _ ≤ ∑I:ι×ι×ι,(B I).card := card_biUnion_le
    _ ≤ ∑_I:ι×ι×ι,E.card := sum_le_sum (fun I _=>one I)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_id]; ring

/-- For a family of allowed affine shapes, allow the vertical line as
well. The total number of pairs is at most p times the number of lines. -/
def shapeLines (L : Finset (ZMod p)) : Finset (ZMod p×ZMod p) :=
  (univ.image (fun x:ZMod p=>(0,x))) ∪ L.biUnion (fun l=>univ.image (fun x:ZMod p=>(x,l*x)))

theorem shape_size (L : Finset (ZMod p)) : (shapeLines L).card≤p*(1+L.card) := by
  calc
    _ ≤ (univ.image (fun x:ZMod p=>((0,x):ZMod p×ZMod p))).card +
      (L.biUnion (fun l=>univ.image (fun x:ZMod p=>(x,l*x)))).card := card_union_le _ _
    _ ≤ univ.card (α:=ZMod p)+∑l∈L,(univ.image (fun x:ZMod p=>(x,l*x))).card :=
      Nat.add_le_add card_image_le card_biUnion_le
    _ ≤ univ.card (α:=ZMod p)+∑_l∈L,univ.card (α:=ZMod p) :=
      Nat.add_le_add_left (sum_le_sum (fun _ _=>card_image_le)) _
    _ = _ := by simp; ring

omit [Fact p.Prime] in
private theorem card_pairs (A : Finset (ZMod p)) (R : ZMod p→ZMod p→Prop) [DecidableRel R] :
    (∑x∈A,(A.filter (R x)).card)=((A×ˢA).filter (fun z=>R z.1 z.2)).card := by
  rw [card_filter,sum_product]
  apply sum_congr rfl
  intro x _
  rw [card_filter]

/-- If every k-term progression in the template starts in one chart or
projects to a pair of differences in E, bound the entire template using
the short interval maximum and the total size of E. -/
theorem size_bound [Fintype ι] (s t : ι→ZMod p) (nonzero : ∀i,s i≠0)
    (sep : ∀i j l,s i+s l=s j+s j→s i=s j)
    (c : ZMod p→ι) (A : Finset (ZMod p)) (E : Finset (ZMod p×ZMod p))
    {k b m : ℕ} (hk : 2≤k) (small : m≤p)
    (mass : ∀x∈A,(A.filter (fun y=>s (c x)=s (c y))).card≤b)
    (cap : ∀x d:ZMod p,(∀j:ℕ,j<k→x+j*d∈A) → s (c x)=s (c (x+d)) ∨
      diffs s t (c x,c (x+d),c (2*(x+d)-x)) (x,x+d)∈E) :
    m*p*A.card≤p^2*r k m+m^2*(A.card*b+Fintype.card ι^3*E.card) := by
  let Q (x y:ZMod p) := s (c x)=s (c y)
  let T (x y:ZMod p) := diffs s t (c x,c y,c (2*y-x)) (x,y)∈E
  let R (x y:ZMod p) := Q x y ∨ T x y
  have h := Erdos142GuardDensity.pair_bound hk A R cap small
  let U := (A×ˢA).filter (fun z=>Q z.1 z.2)
  let V := univ.filter (fun z:ZMod p×ZMod p=>¬Q z.1 z.2 ∧ T z.1 z.2)
  have vol : (∑x∈A,(A.filter (R x)).card)≤A.card*b+Fintype.card ι^3*E.card := by
    rw [card_pairs]
    have sub : (A×ˢA).filter (fun z=>R z.1 z.2)⊆U∪V := by
      intro z hz
      obtain ⟨fit,rc⟩ := mem_filter.mp hz
      by_cases eq : Q z.1 z.2
      · exact mem_union_left _ (mem_filter.mpr ⟨fit,eq⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,eq,rc.resolve_left eq⟩)
    have one : U.card≤A.card*b := by
      dsimp only [U]
      rw [←card_pairs A Q]
      exact (sum_le_sum mass).trans_eq (by simp)
    exact ((card_le_card sub).trans (card_union_le _ _)).trans
      (Nat.add_le_add one (mixed_bound s t nonzero sep c E))
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ vol) _)

/-- Relative differences of any three entries in one k-term progression,
in any order. -/
def gridShapes (p k : ℕ) [NeZero p] : Finset (ZMod p×ZMod p) := by
  classical
  exact univ.image (fun z:Fin k×Fin k×Fin k×ZMod p=>
    (((z.2.1.val:ZMod p)-z.1.val)*z.2.2.2,((z.2.2.1.val:ZMod p)-z.1.val)*z.2.2.2))

theorem grid_size (k : ℕ) : (gridShapes p k).card≤k^3*p := by
  calc
    _ ≤ Fintype.card (Fin k×Fin k×Fin k×ZMod p) := by
      unfold gridShapes
      exact card_image_le.trans_eq (card_univ (α:=Fin k×Fin k×Fin k×ZMod p))
    _ = _ := by simp only [Fintype.card_prod,Fintype.card_fin,ZMod.card]; ring

/-- A template preserving every genuine k-cap may use arbitrary cuts,
translations and permutations of the k lifted points. Its mixed chart
progressions can only have shapes in the short progression grid. -/
theorem universal [Fintype ι] (s t : ι→ZMod p) (nonzero : ∀i,s i≠0)
    (sep : ∀i j l,s i+s l=s j+s j→s i=s j)
    (c : ZMod p→ι) (A : Finset (ZMod p)) {k b m : ℕ}
    (hk : 3≤k) (kp : k≤p) (small : m≤p)
    (mass : ∀x∈A,(A.filter (fun y=>s (c x)=s (c y))).card≤b)
    (preserves : ∀S:Finset (ZMod p),Folds.Free k S→
      Folds.Free k (A.filter (fun x=>chart s t (c x) x∈S))) :
    m*p*A.card≤p^2*r k m+m^2*(A.card*b+Fintype.card ι^3*(k^3*p)) := by
  let read (x:ZMod p) := chart s t (c x) x
  have fit (x d:ZMod p) (hit:∀j:ℕ,j<k→x+j*d∈A) :
      s (c x)=s (c (x+d)) ∨ diffs s t (c x,c (x+d),c (2*(x+d)-x)) (x,x+d)∈gridShapes p k := by
    by_cases dz : d=0
    · simp [dz]
    right
    let V := (range k).image (fun j:ℕ=>read (x+(j:ZMod p)*d))
    have bad : ¬Folds.Free k V := by
      intro hf
      apply dz (preserves V hf x d _)
      intro j hj
      exact mem_filter.mpr ⟨hit j hj,mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩⟩
    unfold Folds.Free at bad
    push Not at bad
    obtain ⟨a,e,sub,ne⟩ := bad
    let W := (range k).image (fun j:ℕ=>a+(j:ZMod p)*e)
    have incl : W⊆V := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact sub j (mem_range.mp hj)
    have full : W.card=k := by
      have inj : Set.InjOn (fun j:ℕ=>a+(j:ZMod p)*e) (range k) := by
        intro i hi j hj eq
        have cast_eq := mul_right_cancel₀ ne (add_left_cancel eq)
        simpa only [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le kp),
          ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le kp)] using congrArg ZMod.val cast_eq
      exact (card_image_of_injOn inj).trans (card_range _)
    have eq : W=V := eq_of_subset_of_card_le incl (by rw [full]; exact card_image_le.trans_eq (card_range _))
    have member (i:ℕ) (hi:i<k) : ∃j:Fin k, a+(j.val:ZMod p)*e=read (x+(i:ZMod p)*d) := by
      have h : read (x+(i:ZMod p)*d)∈V := mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
      rw [←eq] at h
      obtain ⟨j,hj,rep⟩ := mem_image.mp h
      exact ⟨⟨j,mem_range.mp hj⟩,rep⟩
    obtain ⟨i,hi⟩ := member 0 (by omega)
    obtain ⟨j,hj⟩ := member 1 (by omega)
    obtain ⟨l,hl⟩ := member 2 (by omega)
    simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_mul,one_mul,add_zero] at hi hj hl
    have last : 2*(x+d)-x=x+2*d := by ring
    unfold gridShapes
    apply mem_image.mpr
    refine ⟨(i,j,l,e),mem_univ _,?_⟩
    change (((j.val:ZMod p)-i.val)*e,((l.val:ZMod p)-i.val)*e)=
      (read (x+d)-read x,read (2*(x+d)-x)-read x)
    rw [last,←hi,←hj,←hl]
    congr 1 <;> ring
  have h := size_bound s t nonzero sep c A (gridShapes p k) (by omega : 2≤k) small mass fit
  exact h.trans (by gcongr; exact grid_size k)

/-- Root-of-unity inverse slopes meet the geometric hypothesis, in every
order satisfying the cyclotomic bound. -/
theorem orbit_universal {g : ZMod p} {h : ℕ} (hp : 0<h) (prim : IsPrimitiveRoot g h)
    (large : 4^h.totient<p) (t : Fin h→ZMod p) (c : ZMod p→Fin h) (A : Finset (ZMod p))
    {k b m : ℕ} (hk : 3≤k) (kp : k≤p) (small : m≤p)
    (mass : ∀x∈A,(A.filter (fun y=>g^(c x).val=g^(c y).val)).card≤b)
    (preserves : ∀S:Finset (ZMod p),Folds.Free k S→
      Folds.Free k (A.filter (fun x=>chart (fun i:Fin h=>g^i.val) t (c x) x∈S))) :
    m*p*A.card≤p^2*r k m+m^2*(A.card*b+h^3*(k^3*p)) := by
  let s (i:Fin h) := g^i.val
  have free := Erdos142OrbitIndependence.orbit_three_free hp prim large
  have inside (i:Fin h) : s i∈Erdos142OrbitIndependence.powers g h :=
    mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,rfl⟩
  have sep (i j l:Fin h) (eq:s i+s l=s j+s j) := free (inside i) (inside j) (inside l) eq
  have nz (i:Fin h) : s i≠0 := pow_ne_zero _ (prim.ne_zero hp.ne')
  simpa only [Fintype.card_fin] using universal s t nz sep c A hk kp small mass preserves

end Erdos142ChartShapes
