import Erdos142Erasure

/-! A transversal of the midpoints of shorter odd-step progressions bounds the
loss in doubling an interval. A half-integer midpoint u+1/2 is indexed by u. -/
namespace Erdos142MidpointCover
open Finset Erdos142General Erdos142Erasure

def Marks (k : ℕ) (A T : Finset ℕ) : Prop :=
  ∀ a e : ℕ, (∀ j<(k+1)/2, a+j*(2*e+1)∈A) →
    ∃ j, j+1<(k+1)/2 ∧ a+j*(2*e+1)+e∈T

private def low (A T : Finset ℕ) (t : ℕ) := A \ T.image (fun u => u+t+1)
private def high (A T : Finset ℕ) (t : ℕ) := (shift A t) \ T

private theorem layers {k N : ℕ} (hk : 3≤k) {A T : Finset ℕ}
    (sub : A ⊆ range N) (free : APFree k A) (mark : Marks k A T) (t : ℕ) :
    (low A T t).card + (high A T t).card ≤ r k (2*(N+t+1)) := by
  let E := low A T t
  let O := high A T t
  let C := E.image (fun x => 2*x) ∪ O.image (fun y => 2*y+1)
  have even_hit (x : ℕ) (hx : 2*x∈C) : x∈E := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨y,hy,e⟩ := mem_image.mp h
      exact (show x=y by omega) ▸ hy
    · obtain ⟨y,_,e⟩ := mem_image.mp h
      omega
  have odd_hit (y : ℕ) (hy : 2*y+1∈C) : y∈O := by
    rcases mem_union.mp hy with h|h
    · obtain ⟨x,_,e⟩ := mem_image.mp h
      omega
    · obtain ⟨x,hx,e⟩ := mem_image.mp h
      exact (show y=x by omega) ▸ hx
  have recover {w : ℕ} (hw : w+t∈O) : w∈A := by
    obtain ⟨x,hx,e⟩ := mem_image.mp (mem_sdiff.mp hw).1
    exact (show w=x by omega) ▸ hx
  have valid : APFree k C := by
    intro a d hit
    have ini : a∈C := by simpa using hit 0 (by omega)
    rcases mem_union.mp ini with h0 | h1
    · obtain ⟨x,_,ex⟩ := mem_image.mp h0
      subst a
      obtain ⟨e,ed⟩ : ∃e, d=2*e ∨ d=2*e+1 := ⟨d/2,by omega⟩
      rcases ed with rfl|rfl
      · have ze := free x e (fun j hj => (mem_sdiff.mp (even_hit (x+j*e) (by
          convert hit j hj using 1; ring))).1)
        omega
      · obtain ⟨j,hj,m⟩ := mark x e (fun i hi => (mem_sdiff.mp (even_hit (x+i*(2*e+1)) (by
          convert hit (2*i) (by omega) using 1; ring))).1)
        have h := odd_hit (x+j*(2*e+1)+e) (by
          convert hit (2*j+1) (by omega) using 1; ring)
        exact False.elim ((mem_sdiff.mp h).2 m)
    · obtain ⟨y,hy,ey⟩ := mem_image.mp h1
      obtain ⟨x,_,ex⟩ := mem_image.mp (mem_sdiff.mp hy).1
      subst y a
      obtain ⟨e,ed⟩ : ∃e, d=2*e ∨ d=2*e+1 := ⟨d/2,by omega⟩
      rcases ed with rfl|rfl
      · have ze := free x e (fun j hj => recover (odd_hit (x+j*e+t) (by
          convert hit j hj using 1; ring)))
        omega
      · obtain ⟨j,hj,m⟩ := mark x e (fun i hi => recover (odd_hit (x+i*(2*e+1)+t) (by
          convert hit (2*i) (by omega) using 1; ring)))
        have h := even_hit (x+j*(2*e+1)+e+t+1) (by
          convert hit (2*j+1) (by omega) using 1; ring)
        exact False.elim ((mem_sdiff.mp h).2 (mem_image.mpr ⟨_,m,rfl⟩))
  have fit : C⊆range (2*(N+t+1)) := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (by have := mem_range.mp (sub (mem_sdiff.mp hx).1); omega)
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_sdiff.mp hy).1
      exact mem_range.mpr (by have := mem_range.mp (sub hx); omega)
  have dis : Disjoint (E.image (fun x => 2*x)) (O.image (fun y => 2*y+1)) := by
    rw [disjoint_left]
    rintro z hz he
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    obtain ⟨y,_,e⟩ := mem_image.mp he
    omega
  have card : C.card=E.card+O.card := by
    rw [card_union_of_disjoint dis,
      card_image_of_injective _ (fun x y (e : 2*x=2*y) => by omega),
      card_image_of_injective _ (fun x y (e : 2*x+1=2*y+1) => by omega)]
  exact card ▸ le_r fit valid

private theorem forward {k h : ℕ} {A : Finset ℕ} (free : APFree k A) (T : Finset ℕ) :
    (∑t∈range h,(A∩T.image (fun u => u+t+1)).card)≤T.card*r k h := by
  classical
  have eq (t : ℕ) :
      A∩T.image (fun u => u+t+1) = (T.filter (fun u => u+t+1∈A)).image (fun u => u+t+1) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ha,hi⟩ := mem_inter.mp hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,ha⟩,rfl⟩
    · intro hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨(mem_filter.mp hu).2,mem_image.mpr ⟨u,(mem_filter.mp hu).1,rfl⟩⟩
  have per (u : ℕ) : ((range h).filter (fun t => u+t+1∈A)).card≤r k h := by
    apply le_r (filter_subset _ _)
    intro a d hit
    apply free (u+a+1) d
    intro j hj
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using (mem_filter.mp (hit j hj)).2
  calc
    _ = ∑t∈range h, ∑u∈T, (if u+t+1∈A then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro t _
      rw [eq,card_image_of_injective _ (fun x y (he : x+t+1=y+t+1) => by omega)]
      simp
    _ = ∑u∈T,∑t∈range h,(if u+t+1∈A then 1 else 0 : ℕ) := sum_comm
    _ ≤ ∑_u∈T,r k h := sum_le_sum (fun u _ => by simpa only [sum_boole,Nat.cast_id] using per u)
    _ = _ := by simp

/-- A small gap-midpoint transversal lets two copies survive, up to a cost
bounded by the extremal size of an interval as long as the transversal. -/
theorem doubling {k N : ℕ} (hk : 3≤k) {A T : Finset ℕ}
    (sub : A⊆range N) (free : APFree k A) (mark : Marks k A T) :
    2*A.card ≤ r k (2*N)+4*r k (T.card+1) := by
  let h := T.card+1
  let loss := fun t => (A∩T.image (fun u => u+t+1)).card + ((shift A t)∩T).card
  have total : (∑t∈range h,loss t) ≤ 2*T.card*r k h := by
    dsimp [loss]
    rw [sum_add_distrib,two_mul,Nat.add_mul]
    exact Nat.add_le_add (forward free T) (incidences (by omega) free T)
  obtain ⟨t,ht,small⟩ := (range h).exists_min_image loss (nonempty_range_iff.mpr (by dsimp [h]; omega))
  have bound : loss t≤2*r k h := by
    apply Nat.le_of_mul_le_mul_left (c:=h) _ (by dsimp [h]; omega)
    calc
      _ = ∑_j∈range h,loss t := by simp
      _ ≤ ∑j∈range h,loss j := sum_le_sum small
      _ ≤ 2*T.card*r k h := total
      _ ≤ h*(2*r k h) := by dsimp [h]; nlinarith
  have main := layers hk sub free mark t
  have upper : r k (2*(N+t+1)) ≤ r k (2*N)+2*r k h := by
    calc
      _ ≤ r k (2*N+(h+h)) := r_mono k (by have := mem_range.mp ht; omega)
      _ ≤ r k (2*N)+r k (h+h) := r_add_le k _ _ (by omega)
      _ ≤ r k (2*N)+2*r k h := by have := r_add_le k h h (by omega); omega
  have lo := card_sdiff_add_card_inter A (T.image (fun u => u+t+1))
  have hi := card_sdiff_add_card_inter (shift A t) T
  have card : (shift A t).card=A.card :=
    card_image_of_injective _ (fun x y (e : x+t=y+t) => by omega)
  simp only [low,high] at main
  dsimp only [loss] at bound
  change 2*A.card ≤ r k (2*N)+4*r k h
  omega

end Erdos142MidpointCover
