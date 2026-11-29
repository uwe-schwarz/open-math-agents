import Mathlib

/-! A full box with k−1 sites on each axis inside a k-progression-free set
can be enlarged to k sites on every axis without identifying any translates.
The directions may be arithmetically dependent. -/
noncomputable section
namespace Erdos142BoxPacking
open Finset
open scoped Classical
variable {I G : Type*} [AddCommGroup G]

def Inside (n : ℤ) (u : I → ℤ) := ∀ i, 0≤u i ∧ u i<n

def Avoids (L : ℕ) (A : Set G) :=
  ∀ x h : G, (∀ j : ℕ, j≤L → x+(j:ℤ) • h∈A) → h=0

private def dir (d : ℤ) (s : Bool) : ℤ := if s then (if 0<d then 1 else -1) else 0
private def base (L d : ℤ) (s : Bool) : ℤ :=
  if s then (if 0<d then 0 else L-1) else max d 0

private theorem route {L d : ℤ} (pos : 1≤L) (bound : -L≤d ∧ d≤L) (s : Bool)
    (active : s=true → d≠0) (required : s=false → -L<d ∧ d<L) :
    (∀ j : ℤ, 0≤j → j<L → 0≤base L d s + j*dir d s ∧ base L d s + j*dir d s<L) ∧
      0≤base L d s + L*dir d s-d ∧ base L d s + L*dir d s-d<L := by
  cases s <;> by_cases h : 0<d <;> constructor
  all_goals first | (intro j hj hjL; simp_all [base,dir,max_def] <;> (try split_ifs) <;> omega) | (simp_all [base,dir,max_def] <;> (try split_ifs) <;> omega)

private theorem motion {L : ℕ} (Lpos : 1≤L) (π : (I→ℤ) →+ G) (A B : Set G)
    (free : Avoids L A) (box : ∀ b∈B,∀z,Inside L z → b+π z∈A)
    {b c : G} (hb : b∈B) (hc : c∈B) (d : I→ℤ) (relation : b+π d=c)
    (choice : I→Bool) (bound : ∀i,-(L:ℤ)≤d i ∧ d i≤L)
    (active : ∀i,choice i=true → d i≠0)
    (required : ∀i,choice i=false → -(L:ℤ)<d i ∧ d i<L) :
    π (fun i => dir (d i) (choice i))=0 := by
  let s := fun i => dir (d i) (choice i)
  let r := fun i => base L (d i) (choice i)
  have path (i) := route (by exact_mod_cast Lpos : (1:ℤ)≤L)
    (bound i) (choice i) (active i) (required i)
  apply free (b+π r)
  intro j hj
  by_cases lt : j<L
  · have ins : Inside L (r+(j:ℤ) • s) := fun i=>
      (path i).1 j (Int.natCast_nonneg _) (by exact_mod_cast lt)
    simpa only [map_add,map_zsmul,add_assoc] using box b hb _ ins
  have eq : j=L := by omega
  subst j
  have ins : Inside L (r+(L:ℤ) • s-d) := fun i=>(path i).2
  have point : b+π r+(L:ℤ) • π s = c+π (r+(L:ℤ) • s-d) := by
    rw [←relation,map_sub,map_add,map_zsmul]; abel
  exact point ▸ box c hc _ ins

variable [DecidableEq I]

private theorem interior {L : ℕ} (Lpos : 2≤L) (π : (I→ℤ) →+ G)
    (axes : ∀i,π (Pi.single i 1)≠0) (A B : Set G) (free : Avoids L A)
    (box : ∀ b∈B,∀z,Inside L z → b+π z∈A)
    {b c : G} (hb : b∈B) (hc : c∈B) (d : I→ℤ) (relation : b+π d=c)
    (bound : ∀i,-(L:ℤ)<d i ∧ d i<L) : d=0 := by
  funext i
  change d i=0
  by_contra bad
  let sel (j : I) := decide (j=i)
  have z := motion (by omega) π A B free box hb hc d relation sel
    (fun j=>⟨(bound j).1.le,(bound j).2.le⟩)
    (fun j e=>by obtain rfl : j=i := of_decide_eq_true e; exact bad)
    (fun j _=>bound j)
  have fn : (fun j=>dir (d j) (sel j)) =
      if 0<d i then Pi.single i 1 else -(Pi.single i 1) := by
    funext j
    by_cases eq : j=i
    · subst j; by_cases pos : 0<d i <;> simp [sel,dir,pos]
    · by_cases pos : 0<d i <;> simp [sel,dir,eq,pos,Pi.single_eq_of_ne]
  rw [fn] at z
  by_cases pos : 0<d i <;> simp [pos,axes i] at z

/-- All base and digit representations remain distinct with one additional
site on every axis. -/
theorem injective {L : ℕ} (Lpos : 2≤L) (π : (I→ℤ) →+ G)
    (axes : ∀i,π (Pi.single i 1)≠0) (A B : Set G) (free : Avoids L A)
    (box : ∀ b∈B,∀z,Inside L z → b+π z∈A) :
    Function.Injective (fun z : B × (I→Fin (L+1)) => (z.1:G)+π (fun i=>(z.2 i).val)) := by
  rintro ⟨b,u⟩ ⟨c,v⟩ same
  change (b:G)+π (fun i => ((u i).val:ℤ))=(c:G)+π (fun i => ((v i).val:ℤ)) at same
  let d (i : I) := ((u i).val:ℤ)-(v i).val
  have relation : (b:G)+π d=c := by
    change (b:G)+π ((fun i=>((u i).val:ℤ))-(fun i=>((v i).val:ℤ)))=c
    rw [map_sub,←add_sub_assoc,same]; simp
  have bounds (i : I) : -(L:ℤ)≤d i ∧ d i≤L := by
    dsimp [d]; have := (u i).isLt; have := (v i).isLt; omega
  let sel (i : I) := decide (d i= -(L:ℤ) ∨ d i=L)
  let s (i : I) := dir (d i) (sel i)
  have zero : π s=0 := motion (by omega) π A B free box b.property c.property d relation sel
    bounds (fun i hi=>by have := of_decide_eq_true hi; omega)
      (fun i hi=>by have := of_decide_eq_false hi; have := bounds i; omega)
  have short (i : I) : -(L:ℤ)<s i ∧ s i<L := by
    dsimp only [s,dir]
    split_ifs <;> omega
  have van := interior Lpos π axes A B free box b.property b.property s
    (by simp [zero]) short
  have strict (i : I) : -(L:ℤ)<d i ∧ d i<L := by
    have h := congrFun van i
    change dir (d i) (sel i)=0 at h
    by_contra! fail
    have lim := bounds i
    have seltrue : sel i=true := decide_eq_true (by omega)
    by_cases pos : 0<d i <;> simp [dir,seltrue,pos] at h
  have dz := interior Lpos π axes A B free box b.property c.property d relation strict
  have eq : u=v := funext (fun i=> Fin.ext (by
    have h := congrFun dz i
    change ((u i).val:ℤ)-(v i).val=0 at h; omega))
  have bc : b=c := Subtype.ext (by simpa [dz] using relation)
  exact Prod.ext bc eq

theorem packing [Fintype I] [Fintype G] {L : ℕ} (Lpos : 2≤L) (π : (I→ℤ) →+ G)
    (axes : ∀i,π (Pi.single i 1)≠0) (A : Set G) (B : Finset G) (free : Avoids L A)
    (box : ∀ b∈B,∀z,Inside L z → b+π z∈A) :
    B.card*(L+1)^Fintype.card I ≤ Fintype.card G := by
  simpa using Fintype.card_le_of_injective _ (injective Lpos π axes A B free box)

end Erdos142BoxPacking
