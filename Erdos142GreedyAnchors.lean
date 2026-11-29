import Erdos142JumpDoubling

/-!
# Greedy block covers and additive squares
A set that needs s+1 intervals of width n has s+1 successive anchor sites
spaced at least n apart. Equal adjacent block sums in their excess gaps would
give a three-term arithmetic progression of sites.
-/

namespace Erdos142GreedyAnchors

open Finset Erdos142General

private theorem window {k n a : ℕ} {A : Finset ℕ} (free : APFree k A)
    (low : ∀ x ∈ A, a ≤ x) : (A.filter (· < a+n)).card ≤ r k n := by
  let B := (range n).filter (fun z => a+z ∈ A)
  have cap : B.card ≤ r k n := le_r (fun _ h => (mem_filter.mp h).1) (by
    intro x d h
    exact free (a+x) d (fun j hj => by simpa [Nat.add_assoc] using (mem_filter.mp (h j hj)).2))
  have fit : A.filter (· < a+n) ⊆ B.image (fun z => a+z) := by
    intro x h
    obtain ⟨hx,hn⟩ := mem_filter.mp h
    have hl := low x hx
    have he : a+(x-a)=x := by omega
    exact mem_image.mpr ⟨x-a,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [he]⟩,he⟩
  exact (card_le_card fit).trans (card_image_le.trans cap)

/-- A cap with more than s local maxima worth of sites contains s+1 separated anchors. -/
theorem anchors {k n : ℕ} (s : ℕ) {A : Finset ℕ} (free : APFree k A)
    (large : s*r k n < A.card) : ∃ f : ℕ → ℕ,
    (∀ i ≤ s, f i ∈ A) ∧ (∀ i < s, f i+n ≤ f (i+1)) := by
  classical
  induction s generalizing A with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by simpa using large)
    exact ⟨fun _ => x,fun _ _ => hx,by simp⟩
  | succ s ih =>
    have ne : A.Nonempty := card_pos.mp (by omega)
    let a := A.min' ne
    have ha : a ∈ A := min'_mem A ne
    have lo : ∀ x ∈ A, a ≤ x := fun _ h => min'_le A _ h
    let B := A.filter (fun y => ¬ y < a+n)
    have split := card_filter_add_card_filter_not (s:=A) (fun y => y < a+n)
    have spare := window (n:=n) free lo
    rw [Nat.succ_mul] at large
    have big : s*r k n < B.card := by dsimp [B]; omega
    obtain ⟨f,mem,sep⟩ := ih (A:=B)
      (fun x d h => free x d (fun j hj => (mem_filter.mp (h j hj)).1)) big
    refine ⟨fun i => Nat.casesOn i a f,?_,?_⟩
    · rintro (_|i) hi
      · exact ha
      · exact (mem_filter.mp (mem i (by omega))).1
    · rintro (_|i) hi
      · exact Nat.le_of_not_lt (mem_filter.mp (mem 0 (Nat.zero_le _))).2
      · exact sep i (by omega)

structure Excess (e : ℕ → ℕ) (s : ℕ) : Prop where
  next : ∀ i < s, e i ≤ e (i+1)
  separated : ∀ i d, 0 < d → i+2*d ≤ s → e i+e (i+2*d) ≠ 2*e (i+d)

theorem Excess.ordered {e : ℕ → ℕ} {s : ℕ} (h : Excess e s) {i j : ℕ}
    (hl : i ≤ j) (hr : j ≤ s) : e i ≤ e j := by
  induction j,hl using Nat.le_induction with
  | base => rfl
  | succ j hj ih => exact (ih (by omega)).trans (h.next j (by omega))

/-- Any certified lower bound on the excess of an additive-square-free word
gives an unconditional upper bound on the interval extremum. -/
theorem transfer {s w n : ℕ} (hn : 0 < n)
    (bound : ∀ e : ℕ → ℕ, Excess e s → w ≤ e s) : r 3 (s*n+w) ≤ s*r 3 n := by
  by_contra! bad
  obtain ⟨A,fit,free,size⟩ := r_spec (k:=3) (by decide) (s*n+w)
  obtain ⟨f,mem,sep⟩ := anchors s free (size.symm ▸ bad)
  have lower (i : ℕ) (hi : i ≤ s) : i*n ≤ f i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans (sep i (by omega))
  let e (i : ℕ) := f i-i*n
  have eq (i : ℕ) (hi : i ≤ s) : i*n+e i=f i := by
    have := lower i hi
    dsimp [e]
    omega
  have inc (i : ℕ) (hi : i < s) : e i ≤ e (i+1) := by
    have h1 := eq i (by omega)
    have h2 := eq (i+1) (by omega)
    have h3 := sep i hi
    rw [Nat.succ_mul] at h2
    omega
  have no (i d : ℕ) (hd : 0 < d) (hi : i+2*d ≤ s) : e i+e (i+2*d) ≠ 2*e (i+d) := by
    intro impossible
    have start := eq i (by omega)
    have middle := eq (i+d) (by omega)
    have last := eq (i+2*d) hi
    simp only [Nat.add_mul,Nat.mul_assoc] at middle last
    have ordered (u v : ℕ) (hu : u ≤ v) (hv : v ≤ s) : e u ≤ e v := by
      induction v,hu using Nat.le_induction with
      | base => rfl
      | succ v h ih => exact (ih (by omega)).trans (inc v (by omega))
    have ev := ordered i (i+d) (by omega) (by omega)
    have hdn : 0 < d*n := Nat.mul_pos hd hn
    let delta := f (i+d)-f i
    have pos : 0 < delta := by dsimp [delta]; omega
    have endeq : f i+2*delta=f (i+2*d) := by dsimp [delta]; omega
    have absurd := free (f i) delta (by
      intro j hj
      interval_cases j
      · simpa using mem i (by omega)
      · simpa [delta,show f i ≤ f (i+d) by omega] using mem (i+d) (by omega)
      · simpa only [endeq] using mem (i+2*d) hi)
    omega
  have low := bound e ⟨inc,no⟩
  have top := mem_range.mp (fit (mem s le_rfl))
  have := eq s le_rfl
  omega

theorem Excess.dyadic {e : ℕ → ℕ} {s : ℕ} (h : Excess e s) (j i : ℕ)
    (fit : i+2^j ≤ s) : e i+(2^j-1) ≤ e (i+2^j) := by
  induction j generalizing i with
  | zero => simpa using h.next i (by simpa using fit)
  | succ j ih =>
    let d := 2^j
    have hd : 0 < d := by positivity
    have he : 2^(j+1)=2*d := by simp [d,pow_succ,Nat.mul_comm]
    rw [he] at fit ⊢
    have left := ih i (by change i+d ≤ s; omega)
    have right := ih (i+d) (by change i+d+d ≤ s; omega)
    change e i+(d-1) ≤ e (i+d) at left
    change e (i+d)+(d-1) ≤ e (i+d+d) at right
    rw [show i+d+d=i+2*d by omega] at right
    have no := h.separated i d hd fit
    omega

private def coarse (d : ℕ) : ℕ :=
  if 16 ≤ d then 15 else if 8 ≤ d then 7 else if 4 ≤ d then 3 else if 2 ≤ d then 1 else 0

private theorem coarse_bound {s : ℕ} {e : ℕ → ℕ} (h : Excess e s) (i d : ℕ)
    (fit : i+d ≤ s) : e i+coarse d ≤ e (i+d) := by
  have lift (j : ℕ) (small : 2^j ≤ d) : e i+(2^j-1) ≤ e (i+d) :=
    (h.dyadic j i (by omega)).trans (h.ordered (by omega) fit)
  unfold coarse
  split_ifs with h16 h8 h4 h2
  · exact lift 4 h16
  · exact lift 3 h8
  · exact lift 2 h4
  · exact lift 1 h2
  · simpa using h.ordered (show i ≤ i+d by omega) fit

/-- Search the successive excesses of a square-free word with its two endpoint
bounds known. The position bounds discard entire impossible branches. -/
private def search (s H : ℕ) : ℕ → ℕ → (ℕ → ℕ) → Bool
  | 0, _, _ => true
  | fuel+1, i, p => (List.range (H+1-coarse (s-i))).any (fun v =>
      (coarse i ≤ v && p (i-1) ≤ v &&
        (List.range (i/2)).all (fun k =>
          v+p (i-2*(k+1)) != 2*p (i-(k+1)))) &&
          search s H fuel (i+1) (Function.update p i v))

private theorem search_complete {s H : ℕ} {e : ℕ → ℕ} (h : Excess e s) (top : e s ≤ H)
    (fuel i : ℕ) (p : ℕ → ℕ) (fits : i+fuel=s+1)
    (past : ∀ j < i, p j=e j) (origin : i=0 → p 0=0) : search s H fuel i p=true := by
  induction fuel generalizing i p with
  | zero => rfl
  | succ fuel ih =>
    have hi : i ≤ s := by omega
    have right := coarse_bound h i (s-i) (by omega)
    rw [show i+(s-i)=s by omega] at right
    have left := coarse_bound h 0 i (by omega)
    simp at left
    rw [search,List.any_eq_true]
    refine ⟨e i,List.mem_range.mpr (by omega),?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne]
    refine ⟨⟨⟨by omega,?_⟩,?_⟩,?_⟩
    · by_cases hz : i=0
      · simp [hz,origin hz]
      · rw [past _ (by omega)]
        exact h.ordered (by omega) hi
    · intro j hj
      have hj' := List.mem_range.mp hj
      rw [past _ (by omega),past _ (by omega)]
      have bad := h.separated (i-2*(j+1)) (j+1) (by omega) (by omega)
      rw [show i-2*(j+1)+2*(j+1)=i by omega,
        show i-2*(j+1)+(j+1)=i-(j+1) by omega,Nat.add_comm] at bad
      exact bad
    · apply ih (i+1) (Function.update p i (e i)) (by omega)
      · intro j hj
        by_cases eq : j=i
        · simp [eq]
        · simpa [Function.update_of_ne eq] using past j (by omega)
      · omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem seventeen_certificate : search 17 16 18 0 (fun _ => 0)=false := by decide +kernel

/-- Equal blocks can absorb seventeen extra ambient sites, one per block. -/
theorem seventeen (n : ℕ) (hn : 0 < n) : r 3 (17*n+17) ≤ 17*r 3 n := by
  apply transfer hn
  intro e h
  by_contra! small
  have yes := search_complete h (show e 17 ≤ 16 by omega) 18 0 (fun _ => 0)
    (by decide) (by simp) (by simp)
  rw [seventeen_certificate] at yes
  contradiction

/-- Dyadic iteration of the pivot gives an explicit positive additive correction
beyond one extra site per block. -/
theorem repeated (n j : ℕ) (hn : 0 < n) :
    r 3 (2^j*(17*n+18)-1) ≤ 2^j*17*r 3 n := by
  induction j with
  | zero => simpa [Nat.add_assoc] using seventeen n hn
  | succ j ih =>
    have hbase : 0 < 2^j*(17*n+18)-1 := by
      have pos : 0 < 2^j := by positivity
      have bt := Nat.mul_le_mul_right (17*n+18) (show 1 ≤ 2^j by omega)
      rw [Nat.one_mul] at bt
      omega
    have shift := Erdos142JumpDoubling.pivot (k:=3) (m:=2) (by decide) hbase (by decide)
    rw [pow_succ]
    have ar : 2^j*2*(17*n+18)-1=2*(2^j*(17*n+18)-1)+1 := by
      rw [show 2^j*2*(17*n+18)=2*(2^j*(17*n+18)) by ring]
      omega
    rw [ar]
    exact shift.trans (by nlinarith)

end Erdos142GreedyAnchors
