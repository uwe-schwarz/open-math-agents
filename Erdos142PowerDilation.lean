import Erdos142PrimeDilation

/-! # Progression steps and prime-power periods

If `p^e ≤ k`, omitting one residue modulo `p^e` from a set forces the step
of every `k`-term progression in the remaining set to be divisible by `p`.
The same argument applies to the quotient by an already forced divisor.
-/

namespace Erdos142PowerDilation

open Finset Erdos142General

/-- A step coprime to the prime visits every residue in a prime-power period. -/
theorem step_dvd {k p e a d b : ℕ} (hp : p.Prime) (hpk : p^e ≤ k)
    (miss : ∀ j < k, (a+j*d : ZMod (p^e)) ≠ (b : ZMod (p^e))) : p ∣ d := by
  let : NeZero (p^e) := ⟨(pow_pos hp.pos e).ne'⟩
  by_contra nd
  let unit := ZMod.unitOfCoprime d (hp.coprime_pow_of_not_dvd nd : d.Coprime (p^e))
  let index := ((b : ZMod (p^e))-a) * (↑(unit⁻¹) : ZMod (p^e))
  have eqd : (d : ZMod (p^e)) = ↑unit := (ZMod.coe_unitOfCoprime ..).symm
  have hit := miss index.val (index.val_lt.trans_le hpk)
  apply hit
  rw [ZMod.natCast_zmod_val,eqd]
  simp [index,mul_assoc]

/-- At any digit position, a least-populous class has relative cost at most
`1 / p^e`. The resulting divisibility concerns every progression in the set. -/
theorem thin_at {p k q e : ℕ} (hp : p.Prime) (hpk : p^e ≤ k) (hq : 0 < q)
    (A : Finset ℕ) : ∃ S ⊆ A, (p^e-1)*A.card ≤ p^e*S.card ∧
      ∀ a d : ℕ, q ∣ d → (∀ j < k, a+j*d ∈ S) → q*p ∣ d := by
  classical
  let M := p^e
  have hM : 0 < M := pow_pos hp.pos _
  let digit (x : ℕ) := x/q%M
  let F (b : ℕ) := A.filter (fun x => digit x=b)
  have sumF : A.card = ∑ b ∈ range M, (F b).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_range.mpr (Nat.mod_lt _ hM))
  obtain ⟨b,mem,small⟩ := (range M).exists_min_image (fun b => (F b).card)
    (nonempty_range_iff.mpr hM.ne')
  have av : M*(F b).card ≤ A.card := by
    calc
      _ = ∑ _j ∈ range M, (F b).card := by simp
      _ ≤ _ := (sum_le_sum small).trans sumF.ge
  let S := A \ F b
  have cf := card_sdiff_add_card_eq_card (show F b ⊆ A from filter_subset _ _)
  change S.card+(F b).card=A.card at cf
  refine ⟨S,sdiff_subset,?_,?_⟩
  · change (M-1)*A.card ≤ M*S.card
    have mul := congrArg (· * A.card) (show M-1+1=M by omega)
    rw [Nat.add_mul,one_mul] at mul
    nlinarith [congrArg (M*·) cf]
  · rintro a d ⟨d',rfl⟩ hall
    apply Nat.mul_dvd_mul_left
    apply step_dvd (a:=a/q) (b:=b) hp hpk
    intro j hj eq
    have hs := mem_sdiff.mp (hall j hj)
    apply hs.2
    apply mem_filter.mpr ⟨hs.1,?_⟩
    change (a+j*(q*d'))/q%M=b
    rw [show j*(q*d')=q*(j*d') by ring,Nat.add_mul_div_left _ _ hq]
    simpa only [M,←Nat.cast_mul,←Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp mem)]
      using congrArg ZMod.val eq

/-- Successive least-populous deletions force divisibility by `p^h`. -/
theorem thin {p k e : ℕ} (hp : p.Prime) (hpk : p^e ≤ k) (h : ℕ) (A : Finset ℕ) :
    ∃ S ⊆ A, (p^e-1)^h*A.card ≤ (p^e)^h*S.card ∧
      ∀ a d : ℕ, (∀ j < k, a+j*d ∈ S) → p^h ∣ d := by
  induction h with
  | zero => exact ⟨A,Subset.rfl,by simp,by simp⟩
  | succ h ih =>
    obtain ⟨T,subT,sizeT,avoidT⟩ := ih
    obtain ⟨S,subS,sizeS,avoidS⟩ := thin_at (q:=p^h) hp hpk (pow_pos hp.pos _) T
    refine ⟨S,subS.trans subT,?_,?_⟩
    · calc
        _ = (p^e-1)*((p^e-1)^h*A.card) := by ring
        _ ≤ (p^e-1)*((p^e)^h*T.card) := Nat.mul_le_mul_left _ sizeT
        _ = (p^e)^h*((p^e-1)*T.card) := by ring
        _ ≤ (p^e)^h*(p^e*S.card) := Nat.mul_le_mul_left _ sizeS
        _ = _ := by ring
    · intro a d terms
      exact (pow_succ p h) ▸ avoidS a d (avoidT a d (fun j hj => subS (terms j hj))) terms

/-- For an arbitrary interval length, the estimate sums the exact maxima on
the residue rows. Forcing all `h` digit positions costs at most the fraction
`1 - (1 - 1/p^e)^h` of this total. -/
theorem row_lower {p k e : ℕ} (hp : p.Prime) (hpk : p^e ≤ k) (h N : ℕ) :
    (p^e-1)^h * Erdos142PrimeDilation.rowEstimate k (p^h) N ≤ (p^e)^h*r k N :=
  Erdos142PrimeDilation.row_lower_of_thin ((pow_pos hp.pos _).trans_le hpk)
    (pow_pos hp.pos _) (thin hp hpk h)

/-- At a multiple of the dilation factor all residue rows have equal length. -/
theorem dilation {p k e : ℕ} (hp : p.Prime) (hpk : p^e ≤ k) (h N : ℕ) :
    (p^e-1)^h * (p^h*r k N) ≤ (p^e)^h*r k (p^h*N) := by
  have nonzero : 0 < p^h := pow_pos hp.pos _
  simpa [Erdos142PrimeDilation.rowEstimate,Nat.mul_div_cancel_left N nonzero] using
    row_lower hp hpk h (p^h*N)

theorem prime_dilation {p k e : ℕ} (hp : p.Prime) (hpk : p^e ≤ k) (N : ℕ) :
    (p^e-1)*(p*r k N) ≤ p^e*r k (p*N) := by
  simpa only [pow_one] using dilation hp hpk 1 N

/-- Some translate of a cyclic mask retains at least its mean share of any
finite collection of labels. -/
theorem keep_translate {M : ℕ} [NeZero M] (A : Finset ℕ) (f : ℕ → ZMod M)
    (U : Finset (ZMod M)) :
    ∃ b : ZMod M, U.card*A.card ≤ M*(A.filter (fun x => f x+b∈U)).card := by
  classical
  let F (b : ZMod M) := A.filter (fun x => f x+b∈U)
  have row (x : ℕ) : (univ.filter (fun b : ZMod M => f x+b∈U)).card=U.card := by
    apply card_bij' (fun b _ => f x+b) (fun u _ => u-f x)
    · intro b hb; exact (mem_filter.mp hb).2
    · intro u hu; simpa using hu
    · intro b _; abel
    · intro u _; abel
  obtain ⟨b,_,big⟩ := univ.exists_max_image (fun b => (F b).card) univ_nonempty
  refine ⟨b,?_⟩
  calc
    U.card*A.card = ∑ x ∈ A, ∑ s : ZMod M, if f x+s∈U then 1 else 0 := by
      simp [row,Nat.mul_comm]
    _ = ∑ s : ZMod M, (F s).card := by rw [sum_comm]; simp [F]
    _ ≤ ∑ _s : ZMod M, (F b).card := sum_le_sum big
    _ = M*(F b).card := by simp [ZMod.card]

/-- In a least populated low residue modulo `p^e`, restrict the next digit
to a translated cyclic `t`-cap. Every progression of length at least
`t*p^e` surviving this restriction has step divisible by `p`. -/
theorem partial_thin {p k e t : ℕ} (hp : p.Prime) (fit : t*p^e≤k)
    (U : Finset (ZMod p))
    (cap : ∀ a d : ZMod p, (∀ j : Fin t, a+(j.val : ZMod p)*d∈U) → d=0)
    (A : Finset ℕ) :
    ∃ S ⊆ A, (p*p^e-(p-U.card))*A.card ≤ (p*p^e)*S.card ∧
      ∀ a d : ℕ, (∀ j<k, a+j*d∈S) → p∣d := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let M := p^e
  have hM : 0<M := pow_pos hp.pos _
  let F (b : ℕ) := A.filter (fun x => x%M=b)
  have total : A.card=∑b∈range M,(F b).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_range.mpr (Nat.mod_lt x hM))
  obtain ⟨b,hb,small⟩ := (range M).exists_min_image (fun b => (F b).card)
    (nonempty_range_iff.mpr hM.ne')
  have low : M*(F b).card≤A.card := by
    calc
      M*(F b).card = ∑ _i∈range M,(F b).card := by simp
      _ ≤ _ := (sum_le_sum small).trans total.ge
  obtain ⟨z,high⟩ := keep_translate (F b) (fun x => ((x/M:ℕ):ZMod p)) U
  let T := (F b).filter (fun x => ((x/M : ℕ):ZMod p)+z∈U)
  let S := A\(F b) ∪ T
  have TF : T⊆F b := filter_subset _ _
  have FA : F b⊆A := filter_subset _ _
  have dis : Disjoint (A\F b) T := disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hx).2 (TF hy))
  have count : S.card + (F b).card = A.card + T.card := by
    have one := card_sdiff_add_card_eq_card FA
    dsimp only [S]; rw [card_union_of_disjoint dis]; omega
  have uc : U.card≤p := by simpa [ZMod.card] using card_le_univ U
  have comp : p-U.card+U.card=p := Nat.sub_add_cancel uc
  have pp : p≤p*M := Nat.le_mul_of_pos_right p hM
  have comp2 : p*M-(p-U.card)+(p-U.card)=p*M := Nat.sub_add_cancel ((Nat.sub_le ..).trans pp)
  refine ⟨S,union_subset sdiff_subset (TF.trans FA),?_,?_⟩
  · change (p*M-(p-U.card))*A.card≤(p*M)*S.card
    change U.card*(F b).card≤p*T.card at high
    have lhs := congrArg (· * A.card) comp2
    have dh := congrArg (· * (M*(F b).card)) comp
    have bound := Nat.mul_le_mul_left (p-U.card) low
    nlinarith only [lhs,dh,bound,Nat.mul_le_mul_left M high,congrArg (p*M*·) count]
  · intro a d all
    by_contra nd
    obtain ⟨j,hj,he⟩ : ∃ j<M, (a+j*d : ZMod (p^e))=(b:ZMod (p^e)) := by
      by_contra! none
      exact nd (step_dvd hp (le_refl (p^e)) none)
    let : NeZero (p^e) := ⟨hM.ne'⟩
    have lead : (a+j*d)%M=b := by
      have be : b<p^e := mem_range.mp hb
      simpa only [M,←Nat.cast_mul,←Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt be]
        using congrArg ZMod.val he
    have dz := cap (((a+j*d)/M : ℕ)+z) (d:ZMod p) (fun i => by
      have hi : j+i.val*M<k := by
        have q := Nat.mul_le_mul_right M (show i.val+1≤t from i.isLt)
        rw [Nat.add_one_mul] at q
        change t*M≤k at fit
        omega
      have hh := all _ hi
      have e1 : a+(j+i.val*M)*d=(a+j*d)+M*(i.val*d) := by ring
      rw [e1] at hh
      have hhS := mem_union.mp hh
      have residue : ((a+j*d)+M*(i.val*d))%M=b := by simpa only [Nat.add_mul_mod_self_left] using lead
      have hhT := hhS.resolve_left (fun hx => (mem_sdiff.mp hx).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,residue⟩))
      have tag := (mem_filter.mp hhT).2
      rw [Nat.add_mul_div_left _ _ hM] at tag
      push_cast at tag
      convert tag using 1
      abel)
    exact nd ((ZMod.natCast_eq_zero_iff d p).mp dz)

/-- The partial digit restriction bounds the actual unrestricted maximum,
including the contributions from incomplete residue rows. -/
theorem partial_rows {p k e t : ℕ} (hp : p.Prime) (hk : 0<k) (fit : t*p^e≤k)
    (U : Finset (ZMod p))
    (cap : ∀ a d : ZMod p, (∀ j : Fin t, a+(j.val : ZMod p)*d∈U) → d=0)
    (N : ℕ) :
    (p*p^e-(p-U.card))*Erdos142PrimeDilation.rowEstimate k p N ≤ (p*p^e)*r k N :=
  Erdos142PrimeDilation.row_lower_of_thin hk hp.pos (partial_thin hp fit U cap)

/-- The equal-row specialization at a prime dilation. -/
theorem partial_dilation {p k e t : ℕ} (hp : p.Prime) (hk : 0<k) (fit : t*p^e≤k)
    (U : Finset (ZMod p))
    (cap : ∀ a d : ZMod p, (∀ j : Fin t, a+(j.val : ZMod p)*d∈U) → d=0)
    (N : ℕ) :
    (p*p^e-(p-U.card))*(p*r k N) ≤ (p*p^e)*r k (p*N) := by
  simpa [Erdos142PrimeDilation.rowEstimate,Nat.mul_div_cancel_left N hp.pos] using
    partial_rows hp hk fit U cap (p*N)

/-- At every length, tripling permits a factor of at least `7/3` for
progressions of length six or more. -/
theorem tripling_six {k : ℕ} (hk : 6≤k) (N : ℕ) : 7*r k N≤3*r k (3*N) := by
  have cap : ∀ a d : ZMod 3, (∀ j : Fin 2, a+(j.val : ZMod 3)*d∈({0}:Finset (ZMod 3))) → d=0 := by
    decide
  have h := partial_dilation (p:=3) (e:=1) (t:=2) (by decide) (by omega : 0<k) hk {0} cap N
  simp at h
  omega

end Erdos142PowerDilation
