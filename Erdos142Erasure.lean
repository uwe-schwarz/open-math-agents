import Erdos142GeneralPacking

/-! Deterministic resilience of the interval extremum under arbitrary deletions. -/
namespace Erdos142Erasure
open Finset Erdos142General

def shift (A : Finset ℕ) (t : ℕ) : Finset ℕ := A.image (· + t)

theorem shift_free {k : ℕ} {A : Finset ℕ} (hk : 0<k) (free : APFree k A) (t : ℕ) :
    APFree k (shift A t) := by
  intro a d hit
  obtain ⟨b,_,hb⟩ := mem_image.mp (hit 0 hk)
  simp only [Nat.zero_mul,Nat.add_zero] at hb
  apply free b d
  intro j hj
  obtain ⟨x,hx,he⟩ := mem_image.mp (hit j hj)
  exact (show b+j*d=x by omega) ▸ hx

/-- The offsets placing a fixed site in a translate of A form a piece of a
reflected copy of A. -/
private lemma hits_free {k h : ℕ} {A : Finset ℕ} (hk : 0<k) (free : APFree k A) (x : ℕ) :
    APFree k ((range h).filter (fun t => x∈shift A t)) := by
  intro a d hit
  have get (j : ℕ) (hj : j<k) : ∃v∈A, v+(a+j*d)=x :=
    mem_image.mp (mem_filter.mp (hit j hj)).2
  obtain ⟨w,_,hw⟩ := get (k-1) (by omega)
  apply free w d
  intro j hj
  obtain ⟨v,hv,he⟩ := get (k-1-j) (by omega)
  have e : (k-1-j)*d+j*d=(k-1)*d := by
    rw [←Nat.add_mul,show k-1-j+j=k-1 by omega]
  exact (show w+j*d=v by omega) ▸ hv

/-- Total incidence of short translates with any fixed erased set. -/
theorem incidences {k h : ℕ} {A : Finset ℕ} (hk : 0<k)
    (free : APFree k A) (X : Finset ℕ) :
    (∑t∈range h,((shift A t)∩X).card)≤X.card*r k h := by
  classical
  have per (x : ℕ) : ((range h).filter (fun t => x∈shift A t)).card ≤ r k h :=
    le_r (filter_subset _ _) (hits_free hk free x)
  calc
    _ = ∑t∈range h, ∑x∈X, (if x∈shift A t then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro t _
      simp [inter_comm]
    _ = ∑x∈X, ∑t∈range h, (if x∈shift A t then 1 else 0 : ℕ) := sum_comm
    _ ≤ ∑_x∈X, r k h := by
      apply sum_le_sum
      intro x _
      simpa only [sum_boole,Nat.cast_id] using per x
    _ = _ := by simp

/-- For a given collection of erased sites, a short translation of any
progression-free set has an intersection controlled by the local extremum. -/
theorem translate {k h : ℕ} {A : Finset ℕ} (hk : 0<k) (hh : 0<h)
    (free : APFree k A) (X : Finset ℕ) :
    ∃ t<h, h*((shift A t)∩X).card ≤ X.card*r k h := by
  classical
  let loss := fun t => ((shift A t)∩X).card
  have total : (∑t∈range h, loss t) ≤ X.card*r k h := incidences hk free X
  obtain ⟨t,ht,low⟩ := (range h).exists_min_image loss (nonempty_range_iff.mpr hh.ne')
  refine ⟨t,mem_range.mp ht,?_⟩
  calc
    _ = ∑_u∈range h, loss t := by simp [loss]
    _ ≤ ∑u∈range h, loss u := sum_le_sum low
    _ ≤ _ := total

/-- Erasing any m specified sites from an interval costs at most twice the
maximum size of a progression-free set in an interval of length m. -/
theorem erase {k N : ℕ} (hk : 0<k) (X : Finset ℕ) :
    ∃ B ⊆ range N \ X, APFree k B ∧ r k N ≤ B.card+2*r k X.card := by
  classical
  by_cases empty : X=∅
  · subst X
    obtain ⟨B,sub,hb,hc⟩ := r_spec hk N
    exact ⟨B,by simpa using sub,hb,by omega⟩
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  by_cases big : N<X.card
  · refine ⟨∅,empty_subset _,?_,?_⟩
    · intro a d hit
      exact (notMem_empty _ (hit 0 hk)).elim
    · have := r_mono k big.le
      omega
  obtain ⟨A,sub,free,hA⟩ := r_spec hk (N-X.card)
  obtain ⟨t,ht,cost⟩ := translate hk pos free X
  let Y := shift A t
  have loss : (Y∩X).card≤r k X.card := Nat.le_of_mul_le_mul_left cost pos
  have fit : Y⊆range N := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (by have := mem_range.mp (sub ha); omega)
  refine ⟨Y\X,fun y hy => mem_sdiff.mpr ⟨fit (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩,
    fun a d hit => shift_free hk free t a d (fun j hj => (mem_sdiff.mp (hit j hj)).1),?_⟩
  have hY : Y.card=A.card := card_image_of_injective _ (fun x y (e : x+t=y+t) => by omega)
  have split := card_sdiff_add_card_inter Y X
  have add := r_add_le k (N-X.card) X.card hk
  rw [Nat.sub_add_cancel (by omega : X.card≤N)] at add
  omega

/-- A finite uniform modulus of relative resilience. -/
theorem scale {k N j : ℕ} (hk : 3≤k) (X : Finset ℕ) (small : 3^j*X.card≤N) :
    ∃ B ⊆ range N \ X, APFree k B ∧ 2^j*(r k N-B.card)≤2*r k N := by
  obtain ⟨B,sub,free,loss⟩ := erase (N:=N) (by omega : 0<k) X
  have growth : ∀j m, 2^j*r k m ≤ r k (3^j*m) := by
    intro n m
    induction n with
    | zero => simp
    | succ j ih =>
      simpa only [pow_succ',Nat.mul_assoc] using
        (Nat.mul_le_mul_left 2 ih).trans (r_ternary k hk (3^j*m))
  refine ⟨B,sub,free,?_⟩
  have e := Nat.mul_le_mul_left (2^j) (show r k N-B.card ≤ 2*r k X.card by omega)
  have hi := (growth j X.card).trans (r_mono k small)
  calc
    _ ≤ _ := e
    _ = 2*(2^j*r k X.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 hi


/-- An almost optimal packing of disjoint near-maximizers. For m=o(N/r(N))
the error 2*r(m*r(N)) is o(r(N)) by the interval product estimate. -/
theorem many {k N : ℕ} (hk : 0<k) (m : ℕ) :
    ∃ F : ℕ→Finset ℕ, (∀i<m, F i⊆range N ∧ APFree k (F i) ∧
      r k N ≤ (F i).card + 2*r k (m*r k N)) ∧
      ∀i j, i<j → j<m → Disjoint (F i) (F j) := by
  classical
  induction m with
  | zero => exact ⟨fun _ => ∅,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨F,hF,dis⟩ := ih
    let X := (range m).biUnion F
    have size : X.card≤m*r k N := calc
      _ ≤ ∑i∈range m, (F i).card := card_biUnion_le
      _ ≤ ∑_i∈range m, r k N := sum_le_sum (fun i hi =>
        le_r (hF i (mem_range.mp hi)).1 (hF i (mem_range.mp hi)).2.1)
      _ = _ := by simp
    have bigger : m*r k N ≤ (m+1)*r k N := by rw [Nat.succ_mul]; omega
    obtain ⟨B,hB,fr,loss⟩ := erase (N:=N) hk X
    let G := fun i => if i=m then B else F i
    refine ⟨G,?_,?_⟩
    · intro i hi
      by_cases e : i=m
      · rw [show G i=B by simp [G,e]]
        refine ⟨hB.trans sdiff_subset,fr,?_⟩
        exact loss.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (r_mono k (size.trans bigger))) _)
      · rw [show G i=F i by simp [G,e]]
        have old := hF i (by omega)
        exact ⟨old.1,old.2.1,old.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (r_mono k bigger)) _)⟩
    · intro i j hij hj
      have im : i≠m := by omega
      by_cases jm : j=m
      · subst j
        rw [show G i=F i by simp [G,im],show G m=B by simp [G],disjoint_left]
        intro x hx hb
        exact (mem_sdiff.mp (hB hb)).2 (mem_biUnion.mpr ⟨i,mem_range.mpr hij,hx⟩)
      · simpa [G,im,jm] using dis i j hij (by omega)

end Erdos142Erasure
