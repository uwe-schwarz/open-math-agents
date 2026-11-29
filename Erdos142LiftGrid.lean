import Erdos142FlexGrid

/-! Finite certificates for band-dependent integral lifts of a character. -/

namespace Erdos142LiftGrid
open Erdos142FoldGrid

def value (q M : ℕ) (b : ℕ→ℕ) (v n : ℕ) : ℕ :=
  M*(n%(q*v))+(q*v)*b ((n%(q*v))/v)

def Certificate (L q M : ℕ) (J : Finset ℕ) (b : ℕ→ℕ) : Prop :=
  ∀ v A B : ℕ, 1≤v → v≤2*L → A<q*v → B<q*v →
    (∀ j<L, ((A+j*B)%(q*v))/v∈J) → ∀ j, j+2<L →
    value q M b v (A+j*B)+value q M b v (A+(j+2)*B)=2*value q M b v (A+(j+1)*B)

structure Run where
  lo : ℕ
  hi : ℕ
  tag : ℕ
  deriving DecidableEq, Repr

private def bits (v : ℕ) (r : Run) := band (r.lo*v) (r.hi*v)

private def unionBits (f : α→ℕ) : List α → ℕ
  | [] => 0
  | r::rs => f r ||| unionBits f rs

private theorem in_union {i : ℕ} {rs : List α} {f : α→ℕ} :
    (unionBits f rs).testBit i = true ↔ ∃r∈rs, (f r).testBit i=true := by
  induction rs with
  | nil => simp [unionBits]
  | cons r rs ih => simp [unionBits, Nat.testBit_or,ih]

private theorem in_bits {v u : ℕ} (hv : 0<v) (r : Run) :
    (bits v r).testBit u=true ↔ r.lo≤u/v ∧ u/v<r.hi := by
  rw [bits,bit_band,Nat.le_div_iff_mul_le hv,Nat.div_lt_iff_lt_mul hv]

private def link (m M v B δ : ℕ) (r s : Run) : ℕ :=
  let ending := twice m (bits v s) >>> B
  let plain := if s.tag+δ=r.tag then ones (m-B) else 0
  let wrapped := if s.tag+δ=r.tag+M then band (m-B) m else 0
  (bits v r &&& ending) &&& (plain ||| wrapped)

private def links (rs : List Run) (m M v B δ : ℕ) : ℕ :=
  unionBits (fun r => unionBits (link m M v B δ r) rs) rs

private def pass (rs : List Run) (L M m v mask B : ℕ) : Bool :=
  let ok := starts m B (twice m mask) L
  if ok=0 then true else
    let δ := (2*M*B+m)/(2*m)
    let good := starts m B (twice m (links rs m M v B δ)) (L-1)
    (ok &&& good)==ok

def check (L q M : ℕ) (rs : List Run) : Bool :=
  allBelow (fun i =>
    let v := i+1
    allBelow (pass rs L M (q*v) v (unionBits (bits v) rs)) (q*v)) (2*L)

private theorem of_starts {m A B w L : ℕ} (h : (starts m B w L).testBit A=true)
    {j : ℕ} (hj : j<L) : w.testBit (((j*B)%m)+A) = true := by
  induction L with
  | zero => omega
  | succ L ih =>
    simp only [starts,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with a|rfl
    · exact ih h.1 a
    · simpa only [Nat.add_comm] using h.2

private theorem link_step {q M v B δ n : ℕ} {b : ℕ→ℕ} {rs : List Run} (hv : 0<v)
    (hb : B<q*v) (correct : ∀r∈rs,∀i∈Finset.Ico r.lo r.hi, b i=r.tag)
    (h : (links rs (q*v) M v B δ).testBit (n%(q*v))=true) :
    value q M b v (n+B)+(q*v)*δ=value q M b v n+M*B := by
  let m := q*v
  let u := n%m
  have bm : B<m := hb
  have pu : u<m := Nat.mod_lt _ (by omega)
  obtain ⟨r,hr,hits⟩ := in_union.mp h
  obtain ⟨s,hs,he⟩ := in_union.mp hits
  change (link m M v B δ r s).testBit u = true at he
  simp only [link,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,
    Nat.testBit_shiftRight] at he
  have cr := correct r hr (u/v) (Finset.mem_Ico.mpr ((in_bits hv r).mp he.1.1))
  have z := he.1.2
  rw [bit_twice (by omega)] at z
  have hz : (bits v s).testBit ((u+B)%m)=true := by simpa only [Nat.add_comm] using z
  have cs := correct s hs _ (Finset.mem_Ico.mpr ((in_bits hv s).mp hz))
  have red : (n+B)%m=(u+B)%m := (Nat.mod_add_mod ..).symm
  change M*((n+B)%m)+m*b (((n+B)%m)/v)+m*δ=M*u+m*b (u/v)+M*B
  rw [red,cs,cr,Nat.add_assoc (M*_),←Nat.mul_add]
  rcases he.2 with plain|wrapped
  · split_ifs at plain with e
    · simp only [ones,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at plain
      rw [e,Nat.mod_eq_of_lt (by omega : u+B<m)]
      ring
    · simp at plain
  · split_ifs at wrapped with e
    · have w := (bit_band ..).mp wrapped
      have uw : (u+B)%m+m=u+B := by
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
      rw [e]
      nlinarith only [congrArg (M*·) uw]
    · simp at wrapped

theorem of_check {L M q : ℕ} {rs : List Run} {J : Finset ℕ} {b : ℕ→ℕ}
    (cover : ∀i∈J, ∃r∈rs, r.lo ≤ i ∧ i < r.hi)
    (correct : ∀r∈rs,∀i∈Finset.Ico r.lo r.hi, b i=r.tag)
    (hc : check L q M rs=true) : Certificate L q M J b := by
  intro v A B hv hvL hA hB hits j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v≠0)
  let v := i+1
  let m := q*v
  let mask := unionBits (bits v) rs
  let ok := starts m B (twice m mask) L
  let δ := (2*M*B+m)/(2*m)
  let good := starts m B (twice m (links rs m M v B δ)) (L-1)
  have am : A<m := hA
  have bm : B<m := hB
  have eq (k : ℕ) : ((k*B)%m+A)%m=(A+k*B)%m := by rw [Nat.mod_add_mod,Nat.add_comm]
  have hit : ok.testBit A=true := by
    apply bit_starts am
    intro k hk
    have x := Nat.mod_lt (k*B) (show 0<m by omega)
    rw [bit_twice (by omega),eq]
    obtain ⟨r,hr,hd⟩ := cover _ (hits k hk)
    exact in_union.mpr ⟨r,hr,(in_bits hv r).mpr hd⟩
  have ne : ok≠0 := by intro z; simp [z] at hit
  have p := of_allBelow (of_allBelow hc (i:=i) (by omega)) hB
  change (if ok=0 then true else (ok &&& good)==ok)=true at p
  rw [if_neg ne] at p
  have eqb := congrArg (fun x : ℕ => x.testBit A) (of_decide_eq_true p)
  simp only [Nat.testBit_and,hit,Bool.true_and] at eqb
  have st (k : ℕ) (hk : k<L-1) :
      value q M b v (A+(k+1)*B)+m*δ=value q M b v (A+k*B)+M*B := by
    have g := of_starts eqb hk
    have x := Nat.mod_lt (k*B) (show 0<m by omega)
    rw [bit_twice (by omega),eq] at g
    rw [Nat.add_mul,Nat.one_mul,←Nat.add_assoc]
    exact link_step hv bm correct g
  have s0 := st j (by omega)
  have s1 := st (j+1) (by omega)
  rw [show j+1+1=j+2 by omega] at s1
  change value q M b v (A+j*B)+value q M b v (A+(j+2)*B)=2*value q M b v (A+(j+1)*B)
  omega

end Erdos142LiftGrid
