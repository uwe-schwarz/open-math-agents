import Erdos142OddWalks
import Mathlib.Data.Sym.Card
import Erdos142IntervalSumset

/-! Cutting a family of integer strides into independently solvable pieces. -/
namespace Erdos142General.DirectionSeparator

open Finset SimpleGraph Erdos142General.ParityLift.Radius

/-- Two different pieces have distinct vertices and no graph edge between them. -/
def Separated {V : Type*} (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  ∀ I∈P, ∀ J∈P, I≠J → ∀ x∈I, ∀ y∈J, x≠y ∧ ¬G.Adj x y

private theorem ball_increasing {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (x : V) {i R : ℕ} (h : i≤R) : ball G S x i⊆ball G S x R := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (ball_mono G S x _)

/-- A size bound on restricted graph balls gives pairwise independent pieces
covering at least 1/q of any available set. -/
theorem pieces {V : Type*} [DecidableEq V] (G : SimpleGraph V) {K R : ℕ} {q : ℝ}
    (hq : 1≤q) (growth : (K:ℝ)<q^R) (S : Finset V)
    (localSize : ∀ T⊆S, ∀ x∈T, (ball G T x R).card≤K) :
    ∃ P : Finset (Finset V),
      (∀ I∈P, I.Nonempty ∧ I⊆S ∧ I.card≤K) ∧ Separated G P ∧
      (S.card:ℝ)≤q*∑ I∈P, (I.card:ℝ) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨∅,by simp,by simp [Separated],by simp⟩
    have kR := localSize S Subset.rfl x hx
    obtain ⟨i,hi,cheap⟩ := small_boundary_of_ball_size G S x hq
      (lt_of_le_of_lt (by exact_mod_cast kR) growth)
    let I := ball G S x i
    let O := ball G S x (i+1)
    let T := S\O
    have oS : O⊆S := ball_sub G S hx _
    have iO : I⊆O := ball_mono G S x i
    have xi : x∈I := (ball_increasing G S x (Nat.zero_le i)) (by simp [ParityLift.Radius.ball])
    have proper : T ⊂ S := (ssubset_iff_of_subset (sdiff_subset : T⊆S)).mpr
      ⟨x,hx,fun ht => (mem_sdiff.mp ht).2 (iO xi)⟩
    obtain ⟨P,prop,pair,weighted⟩ := ih T proper
      (fun Z zT => localSize Z (zT.trans proper.subset))
    have cross {J : Finset V} (hj : J∈P) {u v : V} (hu : u∈I) (hv : v∈J) :
        u≠v ∧ ¬G.Adj u v := by
      have vt : v∈T := (prop _ hj).2.1 hv
      have vo := (mem_sdiff.mp vt).2
      exact ⟨fun eq => vo (eq ▸ iO hu),fun edge => vo (adj_in_next G S hu (proper.subset vt) edge)⟩
    have fresh : I∉P := fun h => (cross h xi xi).1 rfl
    refine ⟨insert I P,?_,?_,?_⟩
    · intro J hj
      rcases mem_insert.mp hj with rfl|old
      · exact ⟨⟨x,xi⟩,iO.trans oS,(card_le_card (ball_increasing G S x hi.le)).trans kR⟩
      · exact ⟨(prop _ old).1,(prop _ old).2.1.trans proper.subset,(prop _ old).2.2⟩
    · intro J hj L hl ne u uj v vl
      rcases mem_insert.mp hj with ej|jP
      · subst J
        rcases mem_insert.mp hl with el|lP
        · exact (ne el.symm).elim
        · exact cross lP uj vl
      · rcases mem_insert.mp hl with el|lP
        · subst L
          have p := cross jP vl uj
          exact ⟨Ne.symm p.1,fun h => p.2 h.symm⟩
        · exact pair _ jP _ lP ne _ uj _ vl
    · have count : S.card=T.card+O.card := (card_sdiff_add_card_eq_card oS).symm
      rw [count,sum_insert fresh,Nat.cast_add]
      change (O.card:ℝ)≤q*I.card at cheap
      linarith

/-- The step graph uses one edge for consecutive terms at a listed stride. -/
def strideGraph (H : Finset ℕ) : SimpleGraph ℤ where
  Adj x z := x≠z ∧ ∃ h∈H, z=x+(h:ℤ) ∨ x=z+(h:ℤ)
  symm := ⟨by rintro x z ⟨ne,h,hh,move⟩; exact ⟨ne.symm,h,hh,move.symm⟩⟩
  loopless := ⟨fun _ edge => edge.1 rfl⟩

private abbrev Alphabet (H : Finset ℕ) := Option (Bool × ↥H)

private def step {H : Finset ℕ} : Alphabet H → ℤ
  | none => 0
  | some (true,h) => h.val
  | some (false,h) => -(h.val:ℤ)

private def delta {H : Finset ℕ} {i : ℕ} (s : Sym (Alphabet H) i) : ℤ :=
  ((s : Multiset (Alphabet H)).map step).sum

private theorem count_ball (H : Finset ℕ) (S : Finset ℤ) (x : ℤ) (R : ℕ) :
    (ball (strideGraph H) S x R).card≤(2*H.card+R).choose R := by
  classical
  have reach (j : ℕ) {y : ℤ} (hy : y∈ball (strideGraph H) S x j) :
      ∃ a : Sym (Alphabet H) j, y=x+delta a := by
    induction j generalizing y with
    | zero =>
      have eq : y=x := by simpa [ParityLift.Radius.ball] using hy
      exact ⟨Sym.nil,by simpa [delta] using eq⟩
    | succ j ih =>
      rw [ParityLift.Radius.ball] at hy
      rcases mem_union.mp hy with old|new
      · obtain ⟨a,eq⟩ := ih old
        exact ⟨Sym.cons none a,by simpa only [delta,Sym.coe_cons,Multiset.map_cons,Multiset.sum_cons,step,zero_add] using eq⟩
      · obtain ⟨_,z,hz,_,h,hh,move⟩ := mem_filter.mp new
        obtain ⟨a,eq⟩ := ih hz
        rcases move with forward|back
        · refine ⟨Sym.cons (some (true,⟨h,hh⟩)) a,?_⟩
          simp only [delta,Sym.coe_cons,Multiset.map_cons,Multiset.sum_cons,step] at *
          omega
        · refine ⟨Sym.cons (some (false,⟨h,hh⟩)) a,?_⟩
          simp only [delta,Sym.coe_cons,Multiset.map_cons,Multiset.sum_cons,step] at *
          omega
  let img := (univ : Finset (Sym (Alphabet H) R)).image (fun a => x+delta a)
  have fits : ball (strideGraph H) S x R ⊆ img := by
    intro y hy
    obtain ⟨a,he⟩ := reach R hy
    exact mem_image.mpr ⟨a,mem_univ _,he.symm⟩
  have count : Fintype.card (Alphabet H)=2*H.card+1 := by simp [Alphabet]
  calc
    _ ≤ img.card := card_le_card fits
    _ ≤ Fintype.card (Sym (Alphabet H) R) := Finset.card_image_le.trans_eq card_univ
    _ = _ := by rw [Sym.card_sym_eq_choose,count]; congr 1; omega

/-- An input-independent piece size for any finite menu of integer strides. -/
theorem stride_pieces (H : Finset ℕ) (S : Finset ℤ) {R : ℕ} {q : ℝ} (hq : 1≤q)
    (growth : (((2*H.card+R).choose R:ℕ):ℝ)<q^R) :
    ∃ P : Finset (Finset ℤ),
      (∀ I∈P, I.Nonempty ∧ I⊆S ∧ I.card≤(2*H.card+R).choose R) ∧
      Separated (strideGraph H) P ∧ (S.card:ℝ)≤q*∑ I∈P, (I.card:ℝ) :=
  pieces (strideGraph H) hq growth S (fun T _ x _ => count_ball H T x R)

open Erdos142IntervalSumset in
private theorem test_iff {k : ℕ} (hk : 2≤k) (A : Finset ℤ) :
    (∀ a∈A, ∀ b∈A, a<b → ∃ j∈range k, a+(j:ℤ)*(b-a)∉A) ↔ Free k A := by
  constructor
  · intro test a h sites
    by_contra ne
    have first : a∈A := by simpa using sites 0 (by omega)
    have second : a+(h:ℤ)∈A := by simpa using sites 1 (by omega)
    obtain ⟨j,hj,out⟩ := test a first _ second (by omega)
    exact out (by simpa [Nat.cast_mul] using sites j (mem_range.mp hj))
  · intro free a ha b hb less
    by_contra! all
    have diff : (((b-a).toNat:ℕ):ℤ)=b-a := Int.toNat_of_nonneg (by omega)
    have zero := free a (b-a).toNat (fun j hj => by
      simpa only [Nat.cast_mul,diff] using all j (mem_range.mpr hj))
    omega

/-- Exact unrestricted cap size on one finite piece, by testing pairs of sites. -/
def maxOn (k : ℕ) (S : Finset ℤ) : ℕ :=
  (S.powerset.filter (fun A => ∀ a∈A, ∀ b∈A, a<b → ∃ j∈range k, a+(j:ℤ)*(b-a)∉A)).sup card

open Erdos142IntervalSumset in
private theorem le_maxOn {k : ℕ} (hk : 2≤k) {A S : Finset ℤ} (sub : A⊆S)
    (free : Free k A) : A.card≤maxOn k S :=
  le_sup (f:=card) (mem_filter.mpr ⟨mem_powerset.mpr sub,(test_iff hk A).mpr free⟩)

open Erdos142IntervalSumset in
private theorem maxOn_spec {k : ℕ} (hk : 2≤k) (S : Finset ℤ) :
    ∃ A⊆S, Free k A ∧ A.card=maxOn k S := by
  let F := S.powerset.filter (fun A => ∀ a∈A, ∀ b∈A, a<b → ∃ j∈range k, a+(j:ℤ)*(b-a)∉A)
  have hn : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩⟩
  obtain ⟨A,ha,top⟩ := F.exists_max_image card hn
  obtain ⟨ps,ha'⟩ := mem_filter.mp ha
  exact ⟨A,mem_powerset.mp ps,(test_iff hk A).mp ha',
    le_antisymm (le_sup (f:=card) ha) (Finset.sup_le top)⟩

/-- Piecewise optimization gives two explicit bounds, paying once for each
omitted site in the upper bound and once for each marked start in the lower. -/
theorem certificate {k : ℕ} (hk : 2≤k) (H E S : Finset ℤ) (D : Finset ℕ)
    (P : Finset (Finset ℤ)) (covers : P.biUnion id=H) (hs : H⊆S)
    (separate : Separated (strideGraph D) P)
    (marks : ∀ a : ℤ, ∀ h : ℕ, 0<h → h∉D →
      (∀ j<k, a+((j*h:ℕ):ℤ)∈S) → a∈E) :
    (∑ I∈P, maxOn k I)≤maxOn k S+E.card ∧
      maxOn k S≤(∑ I∈P, maxOn k I)+(S\H).card := by
  classical
  choose A sub free top using maxOn_spec hk
  have incl {I : Finset ℤ} (hi : I∈P) : I⊆H := fun x hx =>
    covers ▸ mem_biUnion.mpr ⟨I,hi,hx⟩
  let U := P.biUnion A
  have uH : U⊆H := by
    intro x hx
    obtain ⟨I,hi,xi⟩ := mem_biUnion.mp hx
    exact incl hi (sub I xi)
  have sizeU : U.card=∑ I∈P, maxOn k I := by
    unfold U
    rw [card_biUnion]
    · exact sum_congr rfl fun I _ => top I
    · intro I hi J hj ne
      exact disjoint_left.mpr (fun x xi xj => (separate I hi J hj ne _ (sub I xi) _ (sub J xj)).1 rfl)
  constructor
  · have good : Erdos142IntervalSumset.Free k (U\E) := by
      intro a h sites
      by_contra hn
      have sitesU (j : ℕ) (hj : j<k) : a+((j*h:ℕ):ℤ)∈U := (mem_sdiff.mp (sites j hj)).1
      have hmenu : h∈D := by
        by_contra outside
        have ae := marks a h (by omega) outside (fun j hj => hs (uH (sitesU j hj)))
        exact (mem_sdiff.mp (by simpa using sites 0 (by omega) : a∈U\E)).2 ae
      obtain ⟨I,hi,first⟩ := mem_biUnion.mp (by simpa using sitesU 0 (by omega) : a∈U)
      have same : ∀ j<k, a+((j*h:ℕ):ℤ)∈A I := by
        intro j
        induction j with
        | zero => intro _; simpa using first
        | succ j ih =>
          intro hj
          have here := ih (by omega)
          obtain ⟨J,hj',there⟩ := mem_biUnion.mp (sitesU (j+1) hj)
          have stepEq : a+(((j+1)*h:ℕ):ℤ)=a+((j*h:ℕ):ℤ)+(h:ℤ) := by
            push_cast; ring
          have edge : (strideGraph D).Adj (a+((j*h:ℕ):ℤ)) (a+(((j+1)*h:ℕ):ℤ)) :=
            ⟨by omega,h,hmenu,Or.inl stepEq⟩
          have eq : I=J := by
            by_contra ne
            exact (separate I hi J hj' ne _ (sub I here) _ (sub J there)).2 edge
          simpa [eq] using there
      exact hn (free I a h same)
    have low := le_maxOn hk ((sdiff_subset : U\E⊆U).trans (uH.trans hs)) good
    have decomp := card_sdiff_add_card_inter U E
    have interBound : (U∩E).card≤E.card := card_le_card inter_subset_right
    omega
  · let M := A S
    have decomp := card_sdiff_add_card_inter M H
    have left : (M\H).card≤(S\H).card := card_le_card (fun _ hx => mem_sdiff.mpr ⟨sub S (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)
    have fit : M∩H ⊆ P.biUnion (fun I => M∩I) := by
      intro x hx
      obtain ⟨xm,xh⟩ := mem_inter.mp hx
      rw [← covers] at xh
      obtain ⟨I,hi,hI⟩ := mem_biUnion.mp xh
      exact mem_biUnion.mpr ⟨I,hi,mem_inter.mpr ⟨xm,hI⟩⟩
    have right : (M∩H).card≤∑ I∈P, maxOn k I :=
      calc
        _ ≤ _ := card_le_card fit
        _ ≤ _ := card_biUnion_le
        _ ≤ _ := sum_le_sum fun I _ => le_maxOn hk inter_subset_right
          (fun a h hit => free S a h (fun j hj => (mem_inter.mp (hit j hj)).1))
    have ms : M.card=maxOn k S := top S
    omega

end Erdos142General.DirectionSeparator
