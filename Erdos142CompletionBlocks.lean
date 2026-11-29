import Erdos142CompletionShapes
import Erdos142ThinSumset
import Erdos142RichNeighborhood
import Erdos142GuardRamsey

/-! Assemble finite coordinate blocks for Hales–Jewett inside the set of sites
which can be added to a progression-free set. -/
noncomputable section
namespace Erdos142CompletionBlocks
open Finset Erdos142General Erdos142CompletionShapes Combinatorics
open scoped Classical

/-- Every subset of an interval above a fixed power-saving threshold has
the specified property. The exponent and constant are uniform in the length. -/
def Forces (P : ℕ→Finset ℕ→Prop) : Prop :=
  ∃e C : ℕ, 0<e ∧ 0<C ∧ ∀ (N : ℕ) (S : Finset ℕ), S⊆range N →
    C*(N+1)^(e-1)<S.card^e → P N S

private theorem build_shape {k m : ℕ} (S : Finset ℕ) {lo hi : ℕ}
    (low : lo∈S) (high : hi∈S) (lt : lo<hi)
    (runs : ∀p : Role k,∃a h : ℤ,0<h ∧ ∀t : Fin k,
      ∃x∈S,∃y∈S,left p*x+right p*y=a+t.val*h) :
    ∃v : Cell k m, Shape v ∧ ∀l i,v l i∈S := by
  classical
  choose a h pos x xs y ys line using runs
  let v : Cell k m := fun l w=>match l with
    | .base => lo
    | .mark i => if w=i then hi else lo
    | .run i j p t => if w=i then x p t else if w=j then y p t else lo
  refine ⟨v,⟨?_,?_,?_⟩,?_⟩
  · intro i j ij; simp [v,ij.symm,lt]
  · intro i j ij p
    refine ⟨a p,h p,pos p,fun t=>?_⟩
    simpa [v,ij.symm] using line p t
  · intro i j w wi wj p t u; simp [v,wi,wj]
  · intro l w; cases l with
    | base => exact low
    | mark i => simp only [v]; split <;> assumption
    | run i j p t =>
      simp only [v]; split
      · exact xs p t
      · split
        · exact ys p t
        · exact low

theorem shape_forced (k m : ℕ) (hk : 3≤k) :
    Forces (fun _ S=>∃v : Cell k m,Shape v ∧ ∀l i,v l i∈S) := by
  obtain ⟨e,C,ep,cp,thin⟩ := Erdos142ThinSumset.uniform k hk
  refine ⟨e,C,ep,cp,?_⟩
  intro N S fit large
  have more : 1<S.card := by
    by_contra! few
    have small : S.card^e≤1 := (Nat.pow_le_pow_left few e).trans_eq (one_pow e)
    have pos : 0<C*(N+1)^(e-1) := by positivity
    omega
  obtain ⟨s,hs,t,ht,ne⟩ := one_lt_card.mp more
  have line (p : Role k) := thin N S fit large (left p) (right p)
    (coefficients p).1 (coefficients p).2.1 (coefficients p).2.2.2.1 (coefficients p).2.2.2.2
  rcases lt_or_gt_of_ne ne with ord|ord
  · exact build_shape S hs ht ord line
  · exact build_shape S ht hs ord line

/-- Every coordinate of every word selects a site of H. -/
def Packed (k m : ℕ) (ι : Type) [Fintype ι] (H : Finset ℕ) : Prop :=
  ∃ b : ℕ, ∃ B : ι→Cell k m, (∀i,Shape (B i)) ∧
    ∀ (u : ι→Letter k m) j,b+∑i,B i (u i) j∈H

theorem cons {k m t : ℕ} {H T : Finset ℕ} (prev : Packed k m (Fin t) T)
    (v : Cell k m) (shape : Shape v) (fit : ∀s∈T,∀l j,s+v l j∈H) :
    Packed k m (Fin (t+1)) H := by
  obtain ⟨b,B,shapes,all⟩ := prev
  refine ⟨b,Fin.cons v B,?_,?_⟩
  · exact Fin.cases (by simpa using shape) (fun i=>by simpa using shapes i)
  · intro u j
    have mem := fit _ (all (fun z=>u z.succ) j) (u 0) j
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    simpa only [Nat.add_right_comm,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using mem

/-- A power-size set of candidate sites supports an arbitrary fixed
number of blocks with the prescribed runs. -/
theorem packed_forced (k m : ℕ) (hk : 3≤k) (t : ℕ) :
    Forces (fun _ H=>Packed k m (Fin t) H) := by
  classical
  induction t with
  | zero =>
    refine ⟨1,1,by decide,by decide,?_⟩
    intro N H _ large
    simp only [Nat.pow_one,Nat.sub_self,pow_zero,mul_one] at large
    obtain ⟨b,hb⟩ := card_pos.mp (show 0<H.card by omega)
    refine ⟨b,Fin.elim0,(fun i=>i.elim0),?_⟩
    intro u j; simpa using hb
  | succ t ih =>
    obtain ⟨e₁,C₁,h₁,_,shape⟩ := shape_forced k m hk
    obtain ⟨e₂,C₂,h₂,_,prior⟩ := ih
    let R := Fintype.card (Letter k m × Fin m)
    obtain ⟨E,C,Ep,Cp,rich⟩ := Erdos142RichNeighborhood.rich
      (R:=R) (C₁:=C₁) (C₂:=C₂) h₁ h₂
    refine ⟨E,C,Ep,Cp,?_⟩
    intro N H hf large
    obtain ⟨S,sf,sl,common⟩ := rich N H hf large
    obtain ⟨v,shaped,uses⟩ := shape N S sf sl
    let P := univ.image (fun z : Letter k m × Fin m=>v z.1 z.2)
    have ps : P⊆S := by
      intro p hp; obtain ⟨z,_,rfl⟩ := mem_image.mp hp; exact uses _ _
    have small : P.card≤R := card_image_le.trans (by simp [R])
    obtain ⟨T,tf,tl,fit⟩ := common P ps small
    exact cons (prior N T tf tl) v shaped (fun s hs l j=>
      fit s hs _ (mem_image.mpr ⟨(l,j),mem_univ _,rfl⟩))

private theorem sum_shape {k m} {ι : Type} (B : ι→Cell k m) (shapes : ∀i,Shape (B i))
    (F : Finset ι) (ne : F.Nonempty) : Shape (∑i∈F,B i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp at ne
  | @insert i F ni ih =>
    rw [sum_insert ni]
    rcases F.eq_empty_or_nonempty with rfl|nonempty
    · simpa using shapes i
    · exact (shapes i).add (ih nonempty)

private theorem line_shape {k m} {ι : Type} [Fintype ι] (B : ι→Cell k m)
    (shapes : ∀i,Shape (B i)) (b : ℕ) (l : Line (Letter k m) ι) :
    Shape (fun z j=>b+∑i,B i (l z i) j) := by
  classical
  let var := univ.filter (fun i=>l.idxFun i=none)
  have ne : var.Nonempty := by
    obtain ⟨i,hi⟩ := l.proper; exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let fixed (j : Fin m) := b+∑i,(l.idxFun i).elim 0 (fun w=>B i w j)
  have good := (sum_shape B shapes var ne).translate fixed
  convert good using 1
  ext z j
  rw [Finset.sum_apply z var B,Finset.sum_apply j var (fun i=>B i z)]
  simp only [fixed,var,sum_filter,Nat.add_assoc,←sum_add_distrib]
  apply congrArg (b+·)
  apply sum_congr rfl
  intro i _
  cases e : l.idxFun i <;> simp [Line.coe_apply,e]

/-- A coloring of tuples in a sufficiently large block family is constant on
a full shape, with every coordinate of the shape still in the candidate set. -/
theorem ramsey_dimension (k m : ℕ) (κ : Type) [Finite κ] :
    ∃t : ℕ,∀ (H : Finset ℕ),Packed k m (Fin t) H →
      ∀color : (x : Fin m→ℕ)→(∀j,x j∈H)→κ,
      ∃v : Cell k m,∃inside : ∀l j,v l j∈H, Shape v ∧ ∃c,∀l,color (v l) (inside l)=c := by
  classical
  obtain ⟨ι,inst,hj⟩ := Line.exists_mono_in_high_dimension (Letter k m) κ
  let _ : Fintype ι := inst
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι,?_⟩
  intro H packed color
  obtain ⟨b,B,shapes,sites⟩ := packed
  let W (u : ι→Letter k m) (j : Fin m) := b+∑i,B (e i) (u i) j
  have inside (u j) : W u j∈H := by
    have all := sites (fun i=>u (e.symm i)) j
    have changeIndices := e.sum_comp (fun i=>B i (u (e.symm i)) j)
    simpa only [W,←changeIndices,Equiv.symm_apply_apply] using all
  obtain ⟨l,c,mono⟩ := hj (fun u=>color (W u) (inside u))
  exact ⟨fun z=>W (l z),fun z=>inside (l z),
    line_shape (fun i=>B (e i)) (fun i=>shapes (e i)) b l,c,mono⟩

/-- No such block family exists among individually safe sites of a
near-maximum cap once the dimension accommodates its finite obstruction colors. -/
theorem forbidden {k m : ℕ} (hk : 3≤k) :
    ∃t : ℕ,∀{N : ℕ} (A : Finset ℕ),A⊆range N → APFree k A →
      r k N<A.card+m → ¬Packed k m (Fin t) (addable k N A) := by
  classical
  obtain ⟨t,ramsey⟩ := ramsey_dimension k m (Reason k m)
  refine ⟨t,?_⟩
  intro N A fit cap large packed
  let obs := obstruction hk A fit cap large
  obtain ⟨v,inside,shape,c,mono⟩ := ramsey _ packed
    (fun x safe=>(obs x safe).choose)
  apply no_constant_reason hk A cap v shape c
  intro l
  exact mono l ▸ (obs (v l) (inside l)).choose_spec

/-- For every fixed k and additive deficit d, the number of sites outside
the cap that can be added individually is bounded by a strictly sublinear
power of the interval length. -/
theorem sparse {k : ℕ} (hk : 3≤k) (d : ℕ) :
    ∃e C : ℕ, 0<e ∧ 0<C ∧ ∀{N : ℕ} (A : Finset ℕ), A⊆range N → APFree k A →
      r k N≤A.card+d → (addable k N A).card^e≤C*(N+1)^(e-1) := by
  obtain ⟨t,reject⟩ := forbidden (m:=d+1) hk
  obtain ⟨e,C,ep,cp,force⟩ := packed_forced k (d+1) hk t
  refine ⟨e,C,ep,cp,?_⟩
  intro N A fit cap large
  by_contra! many
  exact reject A fit cap (by omega) (force N _ (filter_subset _ _) many)

/-- Any fixed power saving in the interval length is negligible relative to
the cardinality of a cap with bounded additive deficit. -/
theorem relative_of_bound {k e : ℕ} (hk : 3≤k) (ep : 0<e) (C d L : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,∀a h : ℕ,r k N≤a+d →
      h^e≤C*(N+1)^(e-1) → L*h≤a := by
  let K := (2*L)^e*C*2^(e-1)
  filter_upwards [Erdos142GuardRamsey.dominates (e-1) K,
    (r_tendsto k (by omega)).eventually_ge_atTop (2*d),
    Filter.eventually_ge_atTop (1:ℕ)] with N big high pos
  intro a h deficit bound
  have mono : r 3 N≤r k N := by
    obtain ⟨T,tf,tc,ts⟩ := r_spec (k:=3) (by decide) N
    rw [←ts]; exact le_r tf (fun a d row=>tc a d (fun j hj=>row j (by omega)))
  have base : (N+1)^(e-1)≤2^(e-1)*N^(e-1) := by
    rw [←mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  have paid : (2*L*h)^e≤K*N^(e-1) := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ bound).trans (by
      dsimp only [K]; calc
        _ ≤ (2*L)^e*(C*(2^(e-1)*N^(e-1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ base)
        _ = _ := by ring)
  rw [Nat.sub_add_cancel ep] at big
  have small : 2*L*h<r 3 N := by
    by_contra! ge
    exact big.not_ge ((Nat.pow_le_pow_left ge e).trans paid)
  rw [Nat.mul_assoc] at small
  omega

/-- The exceptional sites are negligible even relative to the size of the
progression-free set. The estimate is uniform over all caps of that deficit. -/
theorem relative {k : ℕ} (hk : 3≤k) (d L : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,∀A : Finset ℕ,A⊆range N → APFree k A →
      r k N≤A.card+d → L*(addable k N A).card≤A.card := by
  obtain ⟨e,C,ep,_,bound⟩ := sparse hk d
  filter_upwards [relative_of_bound hk ep C d L] with N compare
  exact fun A fit cap deficit=>compare _ _ deficit (bound A fit cap deficit)

end Erdos142CompletionBlocks
