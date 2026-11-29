import Erdos142GeneralPacking
import Mathlib.Data.ZMod.Basic

/-! A prime not exceeding the progression length allows all but one low
digit, without any restriction on the progression-free upper digits. -/

namespace Erdos142PrimeDilation
open Finset Erdos142General

/-- Missing one residue forces the common difference to vanish modulo p. -/
theorem step_dvd {k p a d b : ℕ} (hp : p.Prime) (hpk : p≤k)
    (miss : ∀ j<k, (a+j*d : ZMod p) ≠ (b : ZMod p)) : p ∣ d := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra nd
  have nz : (d:ZMod p)≠0 := fun e => nd ((ZMod.natCast_eq_zero_iff d p).mp e)
  let j := ((b-a)/d : ZMod p)
  have hit := miss j.val (j.val_lt.trans_le hpk)
  rw [ZMod.natCast_zmod_val] at hit
  dsimp [j] at hit
  exact hit (by field_simp; ring)

/-- Progression-free variation in every retained residue class is independent. -/
theorem assemble {k p n : ℕ} (hp : p.Prime) (hpk : p≤k) (b : ℕ) (hb : b<p)
    (B : ℕ → Finset ℕ) (sub : ∀ i<p, B i ⊆ range n)
    (free : ∀ i<p, APFree k (B i)) :
    ∃ S ⊆ range (p*n), APFree k S ∧ S.card = ∑ i ∈ (range p).erase b, (B i).card := by
  classical
  let I := (range p).erase b
  let pack (i x : ℕ) := i+p*x
  let T (i : ℕ) := (B i).image (pack i)
  let S := I.biUnion T
  have recover {v : ℕ} (hv : v∈S) : v%p∈I ∧ v/p∈B (v%p) := by
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have ilt := mem_range.mp (mem_of_mem_erase hi)
    simpa only [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ilt,Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt ilt,zero_add] using And.intro hi hx
  refine ⟨S,?_,?_,?_⟩
  · intro v hv
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have ilt := mem_range.mp (mem_of_mem_erase hi)
    have xlt := mem_range.mp (sub i ilt hx)
    apply mem_range.mpr
    change i+p*x<p*n
    have h := Nat.mul_le_mul_left p (show x+1≤n by omega)
    rw [Nat.mul_succ] at h
    omega
  · intro a d hall
    have hd := step_dvd (b:=b) hp hpk (a:=a) (d:=d) (by
        intro j hj he
        have ne := (mem_erase.mp (recover (hall j hj)).1).1
        have e := congrArg ZMod.val he
        apply ne
        simpa only [←Nat.cast_mul,←Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt hb] using e)
    obtain ⟨d',hd'⟩ := hd
    have hq := free (a%p) (Nat.mod_lt _ hp.pos) (a/p) d' (by
      intro j hj
      have fact := (recover (hall j hj)).2
      have mul : j*d=p*(j*d') := by rw [hd']; ring
      simpa only [mul,Nat.add_mul_div_left _ _ hp.pos,Nat.add_mul_mod_self_left] using fact)
    simp [hd',hq]
  · change (I.biUnion T).card = _
    rw [card_biUnion]
    · apply sum_congr rfl
      intro i _
      apply card_image_of_injective
      intro x y eq
      exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel eq)
    · intro i hi j hj ne
      apply disjoint_left.mpr
      intro v hv hw
      obtain ⟨x,hx,ex⟩ := mem_image.mp hv
      obtain ⟨y,hy,ey⟩ := mem_image.mp hw
      have h := congrArg (fun z => z%p) (ex.trans ey.symm)
      have ilt := mem_range.mp (mem_of_mem_erase hi)
      have jlt := mem_range.mp (mem_of_mem_erase hj)
      exact ne (by simpa [pack,Nat.mod_eq_of_lt ilt,Nat.mod_eq_of_lt jlt] using h)


/-- Deleting one least populated digit class at place q removes every step
divisible by q and not by qp. The cost is at most one p-th of any input set. -/
theorem thin_at {p k q : ℕ} (hp : p.Prime) (hpk : p≤k) (hq : 0<q) (A : Finset ℕ) :
    ∃ S⊆A, (p-1)*A.card≤p*S.card ∧
      ∀ a d : ℕ, q∣d → (∀ j<k, a+j*d∈S) → q*p∣d := by
  classical
  let digit (x : ℕ) := x/q%p
  let F (b : ℕ) := A.filter (fun x => digit x=b)
  have sumF : A.card=∑ b∈range p,(F b).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_range.mpr (Nat.mod_lt _ hp.pos))
  obtain ⟨b,mem,small⟩ := (range p).exists_min_image (fun b => (F b).card)
    (nonempty_range_iff.mpr hp.ne_zero)
  have av : p*(F b).card ≤ A.card := by
    calc
      _ = ∑ _j∈range p,(F b).card := by simp
      _ ≤ _ := (sum_le_sum small).trans sumF.ge
  let S := A \ F b
  have sub : S⊆A := sdiff_subset
  have cf := card_sdiff_add_card_eq_card (show F b⊆A from filter_subset _ _)
  change S.card+(F b).card=A.card at cf
  have size : (p-1)*A.card ≤ p*S.card := by
    have hp' : p-1+1=p := by have := hp.pos; omega
    have mul := congrArg (· * A.card) hp'
    rw [Nat.add_mul,one_mul] at mul
    nlinarith [congrArg (p*·) cf]
  refine ⟨S,sub,size,?_⟩
  rintro a d ⟨d',rfl⟩ hall
  have dd : p∣d' := by
    apply step_dvd (a:=a/q) (b:=b) hp hpk
    intro j hj e
    have hs := mem_sdiff.mp (hall j hj)
    apply hs.2
    apply mem_filter.mpr ⟨hs.1,?_⟩
    change (a+j*(q*d'))/q%p=b
    rw [show j*(q*d')=q*(j*d') by ring,Nat.add_mul_div_left _ _ hq]
    simpa only [←Nat.cast_mul,←Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp mem)]
      using congrArg ZMod.val e
  exact Nat.mul_dvd_mul_left q dd

/-- A fixed prime digit sieve starting on an arbitrary finite set. -/
theorem thin {p k : ℕ} (hp : p.Prime) (hpk : p≤k) (h : ℕ) (A : Finset ℕ) :
    ∃ S⊆A, (p-1)^h*A.card≤p^h*S.card ∧
      ∀ a d : ℕ, (∀j<k, a+j*d∈S) → p^h∣d := by
  induction h with
  | zero => exact ⟨A,Subset.rfl,by simp,by simp⟩
  | succ h ih =>
    obtain ⟨T,subT,sizeT,avoidT⟩ := ih
    obtain ⟨S,subS,sizeS,avoidS⟩ := thin_at (q:=p^h) hp hpk (pow_pos hp.pos _) T
    refine ⟨S,subS.trans subT,?_,?_⟩
    · calc
        _ = (p-1)*((p-1)^h*A.card) := by ring
        _ ≤ (p-1)*(p^h*T.card) := Nat.mul_le_mul_left _ sizeT
        _ = p^h*((p-1)*T.card) := by ring
        _ ≤ p^h*(p*S.card) := Nat.mul_le_mul_left _ sizeS
        _ = _ := by ring
    · intro a d terms
      rw [pow_succ]
      exact avoidS a d (avoidT a d (fun j hj => subS (terms j hj))) terms

/-- In particular the first h digits suffice throughout [0,p^h]. -/
theorem dense_interval {p k N h : ℕ} (hp : p.Prime) (hpk : p≤k) (hN : N≤p^h) :
    (p-1)^h*N ≤ p^h*r k N := by
  obtain ⟨S,sub,sz,avoid⟩ := thin hp hpk h (range N)
  have fr : APFree k S := by
    intro a d terms
    by_contra dn
    have term := mem_range.mp (sub (terms 1 (by have := hp.one_lt; omega)))
    simp only [one_mul] at term
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero dn) (avoid a d terms)
    omega
  simpa only [card_range] using sz.trans (Nat.mul_le_mul_left _ (le_r sub fr))


/-- Exact short-row extremal sum, allowing for incomplete residue classes. -/
noncomputable def rowEstimate (k q N : ℕ) : ℕ :=
  ∑ b ∈ range q, r k (N/q + if b<N%q then 1 else 0)

private theorem in_row {N q b i : ℕ} (hq : 0<q) (hb : b<q) :
    b+q*i<N ↔ i<N/q+(if b<N%q then 1 else 0) := by
  have part := Nat.mod_add_div N q
  have hr := Nat.mod_lt N hq
  by_cases cond : b<N%q <;> simp only [cond,ite_true,ite_false,Nat.add_zero]
  all_goals
    constructor
    · intro small
      by_contra! ge
      first
      | have h := Nat.mul_le_mul_left q (show N/q+1≤ i by omega)
        rw [Nat.mul_succ] at h
        omega
      | have h := Nat.mul_le_mul_left q (show N/q≤ i by omega)
        omega
    · intro small
      rcases lt_or_ge i (N/q) with li|li
      · have h := Nat.mul_le_mul_left q (show i+1≤N/q by omega)
        rw [Nat.mul_succ] at h
        omega
      · have : i=N/q := by omega
        subst i
        omega

/-- The sum of exact maxima on the q residue rows bounds the maximum from above. -/
theorem row_upper {k q N : ℕ} (hk : 0<k) (hq : 0<q) : r k N ≤ rowEstimate k q N := by
  classical
  obtain ⟨A,sub,free,card⟩ := r_spec hk N
  let F (b : ℕ) := A.filter (fun x => x%q=b)
  have c : A.card=∑ b∈range q,(F b).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_range.mpr (Nat.mod_lt _ hq))
  rw [←card,c]
  apply sum_le_sum
  intro b hb
  let row := (F b).image (fun x => x/q)
  have lift {i : ℕ} (hi : i∈row) : b+q*i∈A := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,mod⟩ := mem_filter.mp hx
    rwa [←mod,Nat.mod_add_div]
  have same : row.card=(F b).card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    have m1 := (mem_filter.mp hx).2
    have m2 := (mem_filter.mp hy).2
    change x/q=y/q at eq
    calc x = x%q+q*(x/q) := (Nat.mod_add_div ..).symm
         _ = y%q+q*(y/q) := by rw [m1,m2,eq]
         _ = y := Nat.mod_add_div ..
  rw [←same]
  apply le_r
  · intro i hi
    exact mem_range.mpr ((in_row hq (mem_range.mp hb)).mp (mem_range.mp (sub (lift hi))))
  · intro a d terms
    have fact := free (b+q*a) (q*d) (fun j hj => by
      convert lift (terms j hj) using 1; ring)
    rcases Nat.mul_eq_zero.mp fact with hz|hz <;> omega

/-- A divisibility sieve combines independently chosen extremizers from
all residue rows, including the shorter rows at the end of an interval. -/
theorem row_lower_of_thin {k q N u v : ℕ} (hk : 0 < k) (qp : 0 < q)
    (sieve : ∀ A : Finset ℕ, ∃ S ⊆ A, u*A.card ≤ v*S.card ∧
      ∀ a d : ℕ, (∀ j < k, a+j*d ∈ S) → q ∣ d) :
    u*rowEstimate k q N ≤ v*r k N := by
  classical
  let len (b : ℕ) := N/q + if b<N%q then 1 else 0
  choose B sub free card using fun b => r_spec hk (len b)
  let T (b : ℕ) := (B b).image (fun i => b+q*i)
  let A := (range q).biUnion T
  have rem {b x : ℕ} (hb : b<q) (hx : x∈T b) : x%q=b ∧ x/q∈B b := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    simpa [Nat.mod_eq_of_lt hb,Nat.div_eq_of_lt hb,Nat.add_mul_div_left _ _ qp] using hi
  have info {x : ℕ} (hx : x∈A) : x<N ∧ x/q∈B (x%q) := by
    obtain ⟨b,hb,bt⟩ := mem_biUnion.mp hx
    have h := rem (mem_range.mp hb) bt
    refine ⟨?_,h.1.symm ▸ h.2⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp bt
    exact (in_row qp (mem_range.mp hb)).mpr (mem_range.mp (sub b hi))
  have total : A.card=rowEstimate k q N := by
    change ((range q).biUnion T).card=_
    rw [card_biUnion]
    · apply sum_congr rfl
      intro b _
      rw [←card b]
      apply card_image_of_injective
      intro x y eq
      exact Nat.eq_of_mul_eq_mul_left qp (Nat.add_left_cancel eq)
    · intro b hb c hc ne
      apply disjoint_left.mpr
      intro x bx cx
      exact ne ((rem (mem_range.mp hb) bx).1.symm.trans (rem (mem_range.mp hc) cx).1)
  obtain ⟨S,ss,sz,sep⟩ := sieve A
  have fr : APFree k S := by
    intro a d terms
    obtain ⟨e,he⟩ := sep a d terms
    change d=q*e at he
    have eq := free (a%q) (a/q) e (by
      intro j hj
      have v := (info (ss (terms j hj))).2
      have prod : j*d=q*(j*e) := by rw [he]; ring
      simpa only [prod,Nat.add_mul_div_left _ _ qp,Nat.add_mul_mod_self_left] using v)
    simp [he,eq]
  have upper := le_r (fun x hx => mem_range.mpr (info (ss hx)).1) fr
  rw [total] at sz
  exact sz.trans (Nat.mul_le_mul_left _ upper)


/-- The prime-power residue rows can be solved independently with a factor
(1−1/p)^h loss, uniformly in interval length and without boundary errors. -/
theorem row_lower {k p N : ℕ} (hp : p.Prime) (hpk : p≤k) (h : ℕ) :
    (p-1)^h*rowEstimate k (p^h) N ≤ p^h*r k N :=
  row_lower_of_thin (hp.pos.trans_le hpk) (pow_pos hp.pos _) (thin hp hpk h)

private theorem bernoulli_bound {p h X Y : ℕ} (hp : 1<p)
    (size : (p-1)^h*X≤p^h*Y) : (1-(h:ℝ)/p)*X≤Y := by
  have pr : (1:ℝ)<p := by exact_mod_cast hp
  have pp : (0:ℝ)<p := by linarith
  have cast : ((p:ℝ)-1)^h*X≤(p:ℝ)^h*Y := by
    have eq : ((p-1:ℕ):ℝ)=(p:ℝ)-1 := by exact Nat.cast_sub (by omega)
    rw [←eq]
    exact_mod_cast size
  have norm : ((1-(1:ℝ)/p)^h)*X≤Y := by
    rw [show 1-(1:ℝ)/p=(p-1)/p by field_simp,div_pow,div_mul_eq_mul_div]
    exact (div_le_iff₀ (pow_pos pp _)).mpr (by simpa only [mul_comm ((p:ℝ)^h) (Y:ℝ)] using cast)
  have bern := one_add_mul_le_pow (a:=-(1/(p:ℝ))) (by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) pr.le
    norm_num [one_div] at this ⊢
    linarith) h
  have low : 1-(h:ℝ)/p≤(1-(1:ℝ)/p)^h := by
    simpa only [mul_neg,sub_eq_add_neg,div_eq_mul_inv,one_mul] using bern
  exact (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg _)).trans norm

/-- Only the progression length, the prime, and the number of digit positions
enter the relative error. This gives an all-scale estimate with shortening
factor p^h when the progression length varies. -/
theorem row_rate {k p N : ℕ} (hp : p.Prime) (hpk : p≤k) (h : ℕ) :
    (1-(h:ℝ)/p)*(rowEstimate k (p^h) N:ℝ)≤r k N ∧ r k N≤rowEstimate k (p^h) N :=
  ⟨bernoulli_bound hp.one_lt (row_lower hp hpk h),row_upper
    (by have := hp.pos; omega) (pow_pos hp.pos _)⟩

/-- An explicit lower density close to one whenever log base p of the interval
length is small relative to p. -/
theorem dense_rate {k p : ℕ} (hp : p.Prime) (hpk : p≤k) (N : ℕ) :
    (1-(Nat.clog p N:ℝ)/p)*N≤r k N :=
  bernoulli_bound hp.one_lt (dense_interval hp hpk (Nat.le_pow_clog hp.one_lt N))

/-- One deleted class at each listed position suffices to remove all
progressions whose difference is divisible by q and not by qp there. -/
theorem thin_family {p k : ℕ} (hp : p.Prime) (hpk : p≤k) (Q : Finset ℕ)
    (pos : ∀ q∈Q, 0<q) (A : Finset ℕ) :
    ∃ S⊆A, (p-1)^Q.card*A.card≤p^Q.card*S.card ∧
      ∀ a d : ℕ, (∀ j<k, a+j*d∈S) → ∀q∈Q, q∣d → q*p∣d := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨A,Subset.rfl,by simp,by simp⟩
  | @insert q Q notmem ih =>
    obtain ⟨T,st,sz,prev⟩ := ih (fun j hj => pos j (mem_insert_of_mem hj))
    obtain ⟨S,ss,sz',last⟩ := thin_at hp hpk (pos q (mem_insert_self ..)) T
    refine ⟨S,ss.trans st,?_,?_⟩
    · rw [card_insert_of_notMem notmem,pow_succ',pow_succ,Nat.mul_assoc]
      calc
        _ ≤ (p-1)*(p^Q.card*T.card) := Nat.mul_le_mul_left _ sz
        _ = p^Q.card*((p-1)*T.card) := by ring
        _ ≤ p^Q.card*(p*S.card) := Nat.mul_le_mul_left _ sz'
        _ = _ := by ring
    · intro a d terms j hj hd
      rcases mem_insert.mp hj with rfl|hj
      · exact last _ _ hd terms
      · exact prev a d (fun i hi => ss (terms i hi)) j hj hd


theorem prime_dilation {k p : ℕ} (hp : p.Prime) (hpk : p≤k) (N : ℕ) :
    (p-1)*r k N ≤ r k (p*N) := by
  obtain ⟨B,sub,fr,card⟩ := r_spec (k:=k) (by have := hp.pos; omega) N
  obtain ⟨S,ss,free,sz⟩ := assemble hp hpk 0 hp.pos (fun _ => B) (fun _ _ => sub) (fun _ _ => fr)
  have e := le_r ss free
  rw [sz,card] at e
  simpa [card_erase_of_mem (mem_range.mpr hp.pos)] using e

private theorem cover {k : ℕ} (hk : 0<k) (q n : ℕ) :
    r k (q*n)≤q*r k n := by
  induction q with
  | zero =>
    obtain ⟨A,s,_,card⟩ := r_spec hk 0
    have : A=∅ := by simpa using s
    simpa [this] using card.ge
  | succ q ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (r_add_le k _ _ hk).trans (Nat.add_le_add_right ih _)

/-- A full prime residue alphabet with one omission also controls every
smaller integer dilation. For example p=7 gives 5r_k(N)≤3r_k(2N). -/
theorem smaller_dilation {k p : ℕ} (hp : p.Prime) (hpk : p≤k) (q N : ℕ) :
    ((p/q)*q)*r k N ≤ (p/q)*r k (q*N)+r k N := by
  have hk : 0<k := hp.pos.trans_le hpk
  have divmod : (p/q)*q+p%q=p := by rw [Nat.mul_comm (p/q) q]; exact Nat.div_add_mod p q
  have decomp : (p/q)*(q*N)+(p%q)*N=p*N := by
    rw [←Nat.mul_assoc,←Nat.add_mul,divmod]
  have bound : r k (p*N) ≤ (p/q)*r k (q*N)+(p%q)*r k N := by
    rw [←decomp]
    exact (r_add_le k _ _ hk).trans (add_le_add (cover hk _ _) (cover hk _ _))
  have pt := (prime_dilation hp hpk N).trans bound
  have eq₁ := congrArg (· * r k N) divmod
  have eq₂ := congrArg (· * r k N) (show p-1+1=p by have := hp.pos; omega)
  simp only [Nat.add_mul,Nat.one_mul] at eq₁ eq₂
  omega

end Erdos142PrimeDilation
