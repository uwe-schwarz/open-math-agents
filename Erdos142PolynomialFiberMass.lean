import Erdos142GridDegree
import Erdos142QuadraticAtoms

/-! Count common polynomial zeros by testing affine maps through a prescribed zero. -/

noncomputable section
namespace Erdos142PolynomialFiberMass
open Finset MvPolynomial

private theorem balanced {G V : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup V] [Fintype V]
    (f : G →+ V) (hf : Function.Surjective f) (w : V → ℕ) :
    Fintype.card V * (∑ g, w (f g)) = Fintype.card G * ∑ v, w v := by
  classical
  have shift (v : V) : (∑ g, w (f g+v)) = ∑ g, w (f g) := by
    obtain ⟨a,rfl⟩ := hf v
    simp_rw [←map_add]
    exact Equiv.sum_comp (Equiv.addRight a) (fun g => w (f g))
  calc
    _ = ∑ v : V, ∑ g, w (f g+v) := by simp [shift]
    _ = ∑ g : G, ∑ v : V, w (f g+v) := sum_comm
    _ = _ := by
      have each (g : G) : (∑ v, w (f g+v)) = ∑ v,w v := Equiv.sum_comp (Equiv.addLeft (f g)) w
      simp [each]

private def project {q b : ℕ} [Fact q.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod q) V]
    (z : Fin b → ZMod q) : (Fin b → V) →+ V where
  toFun g := ∑ i, z i • g i
  map_zero' := by simp
  map_add' g h := by simp [smul_add,sum_add_distrib]

private theorem project_surj {q b : ℕ} [Fact q.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod q) V]
    {z : Fin b → ZMod q} (hz : z≠0) : Function.Surjective (project (V:=V) z) := by
  obtain ⟨i,hi⟩ : ∃ i,z i≠0 := by contrapose! hz; exact funext hz
  intro y
  refine ⟨Pi.single i ((z i)⁻¹ • y),?_⟩
  change ∑ j, z j • Pi.single i ((z i)⁻¹ • y) j = y
  rw [sum_eq_single i (by intro j _ hn; simp [Pi.single_eq_of_ne hn]) (by simp)]
  simp [smul_smul,hi]

variable {q D r b : ℕ} [Fact q.Prime]
local notation "V" => Fin D → ZMod q
local notation "Z" => Fin b → ZMod q

/-- Every nonempty common zero set has density at least
`(q−1)/(q^b−1)` when the sum of degrees is less than `b`. -/
theorem fiber_mass (P : Fin r → MvPolynomial (Fin D) (ZMod q))
    (hd : (∑ i, (P i).totalDegree)<b) (x : V) (hx : ∀ i, eval x (P i)=0) :
    (q-1)*q^D ≤ (q^b-1)*(univ.filter (fun y : V => ∀ i, eval y (P i)=0)).card := by
  classical
  let S := univ.filter (fun y : V => ∀ i, eval y (P i)=0)
  let mark (y : V) : ℕ := if x+y∈S then 1 else 0
  have per (g : Fin b → V) :
      q-1 ≤ ∑ z ∈ (univ.erase (0 : Z)), mark (project z g) := by
    let f (j : Fin D) : MvPolynomial (Fin b) (ZMod q) := C (x j)+∑ i,C (g i j)*X i
    let Q (i : Fin r) := bind₁ f (P i)
    have dQ (i) : (Q i).totalDegree ≤ (P i).totalDegree := by
      apply Erdos142GridDegree.degree_substitute
      intro j
      apply (totalDegree_add _ _).trans
      apply max_le (by simp)
      apply totalDegree_finsetSum_le
      intro l _
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])
    have hcard := char_dvd_card_solutions_of_fintype_sum_lt q (f:=Q)
      (lt_of_le_of_lt (sum_le_sum fun i _ => dQ i) (by simpa using hd))
    have ev (i : Fin r) (z : Z) : eval z (Q i)=eval (x+project z g) (P i) := by
      change aeval z (bind₁ f (P i))=aeval _ _
      rw [aeval_bind₁]
      apply congrArg (fun t : Fin D → ZMod q => aeval t (P i))
      funext j
      simp [f,project,Finset.sum_apply,mul_comm]
    let zeroes := univ.filter (fun z : Z => ∀ i, eval z (Q i)=0)
    have pos : 0<zeroes.card := card_pos.mpr ⟨0,by simp [zeroes,ev,project,hx]⟩
    have lower : q≤zeroes.card := by
      apply Nat.le_of_dvd pos
      simpa [zeroes,Fintype.card_subtype] using hcard
    have hm (z : Z) : mark (project z g) = if ∀ i,eval z (Q i)=0 then 1 else 0 := by
      simp [mark,S,ev]
    have all : (∑ z : Z, mark (project z g)) = zeroes.card := by simp [hm,zeroes]
    have er := sum_erase_add univ (fun z : Z => mark (project z g)) (mem_univ (0 : Z))
    have hinit : mark (project (0 : Z) g)=1 := by simp [mark,project,S,hx]
    rw [all,hinit] at er
    omega
  have key (z : Z) (hz : z≠0) :
      q^D*(∑ g : Fin b → V, mark (project z g)) = (Fintype.card (Fin b → V))*S.card := by
    have h := balanced (project z) (project_surj hz) mark
    have e := Equiv.sum_comp (Equiv.addLeft x) (fun y : V => if y∈S then (1:ℕ) else 0)
    have hw : (∑ v : V, mark v) = S.card := by
      simp only [mark]
      exact e.trans (by simp)
    rwa [hw,Fintype.card_fun,Fintype.card_fin,ZMod.card] at h
  have hh := sum_le_sum (s:=univ) (fun g _ => per g)
  have hmul := Nat.mul_le_mul_left (q^D) hh
  rw [sum_comm (s:=univ) (t:=univ.erase (0 : Z))] at hmul
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at hmul
  rw [mul_sum] at hmul
  have ee : (∑ z∈univ.erase (0 : Z), q^D*∑ g : Fin b → V, mark (project z g)) =
      (q^b-1)*(Fintype.card (Fin b → V)*S.card) := by
    rw [sum_congr rfl (fun z hz => key z (mem_erase.mp hz).1)]
    simp [ZMod.card]
  rw [ee] at hmul
  apply Nat.le_of_mul_le_mul_left (c:=Fintype.card (Fin b → V)) _ Fintype.card_pos
  simpa only [S, Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hmul

end Erdos142PolynomialFiberMass
