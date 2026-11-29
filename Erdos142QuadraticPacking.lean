import Erdos142QuadraticMask
import Erdos142MaskedPacking

/-! An inner Chinese-remainder packing which rectifies quadratic trajectories
on eleven or more samples, using a two-band alphabet of density 751/3000. -/

noncomputable section
namespace Erdos142QuadraticPacking
open Finset Polynomial Erdos142QuadraticMask Erdos142CoprimeBoxes
  Erdos142FlexibleRadix Erdos142PolynomialShell

/-- Residue coordinate in units of 1/18000 of the circle. -/
def raw (p y : ℕ) : ℝ := 18000*(y%p : ℕ)/(p:ℝ)

def alphabet (p : ℕ) : Finset (Fin p) := by
  classical exact univ.filter fun i => Bands (raw p i.val)

def digit (p y : ℕ) : ℕ :=
  4*(y%p) + if 18000*(y%p)≤1853*p then p else 0

private theorem alphabet_lower (q : ℕ) : 4506*q+1 ≤ (alphabet (18000*q+1)).card := by
  classical
  let p := 18000*q+1
  let f (j : Fin (4506*q+1)) : Fin p :=
    if j.val≤1853*q then ⟨j.val,by dsimp [p]; omega⟩
    else ⟨j.val+1494*q,by dsimp [p]; omega⟩
  have inside (j : Fin (4506*q+1)) : f j∈alphabet p := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold raw
    rw [Nat.mod_eq_of_lt (f j).isLt]
    have hp : (0:ℝ)<p := by dsimp [p]; positivity
    by_cases hj : j.val≤1853*q
    · left
      simp only [f,hj,ite_true]
      refine ⟨by positivity,(div_le_iff₀ hp).mpr ?_⟩
      exact_mod_cast (show 18000*j.val ≤ 1853*p by dsimp [p]; omega)
    · right
      simp only [f,hj,ite_false]
      constructor
      · apply (le_div_iff₀ hp).mpr
        exact_mod_cast (show 3347*p ≤ 18000*(j.val+1494*q) by dsimp [p]; omega)
      · apply (div_lt_iff₀ hp).mpr
        exact_mod_cast (show 18000*(j.val+1494*q)<6000*p by dsimp [p]; omega)
  have inj : Function.Injective f := by
    intro i j he
    have h := congrArg Fin.val he
    apply Fin.ext
    by_cases hi : i.val≤1853*q <;> by_cases hj : j.val≤1853*q <;>
      simp only [f,hi,hj,ite_true,ite_false] at h <;> omega
  simpa using card_le_card_of_injOn f (s:=univ) (fun j _ => inside j) inj.injOn

private theorem digit_cast {p : ℕ} (hp : 0<p) (y : ℕ) :
    (digit p y:ℝ)=(p:ℝ)/4500*folded (raw p y)+p := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hcut : raw p y≤1853 ↔ 18000*(y%p)≤1853*p := by
    rw [raw,div_le_iff₀ hp']; norm_cast
  unfold digit folded
  simp only [hcut]
  split <;> simp [raw] <;> field_simp [hp'.ne'] <;> ring

private theorem digit_injective {p : ℕ} (shape : ∃ q : ℕ, p=18000*q+1) {u v : ℕ}
    (h : digit p u=digit p v) : u%p=v%p := by
  obtain ⟨q,rfl⟩ := shape
  unfold digit at h
  split at h <;> split at h <;> omega

private theorem third_zero {k : ℕ} (z : ℕ→ℕ) (fit : Fits k 2 0 (fun j => (z j:ℝ)))
    (j : ℕ) (hj : j+3<k) :
    (z (j+3):ℝ)-3*z (j+2)+3*z (j+1)-z j=0 := by
  obtain ⟨p,q,hp,hq,he⟩ := fit
  have hq' : q=0 := by simpa using hq
  have h (u) (hu : u<k) : (z u:ℝ)=p.eval (u:ℝ) := by simpa [hq'] using he u hu
  rw [h _ hj,h _ (by omega),h _ (by omega),h _ (by omega)]
  simp only [eval_eq_sum_range' (show p.natDegree<3 by omega),sum_range_succ,sum_range_zero,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

private theorem digit_polynomial {k p : ℕ} (hk : 11≤k) (hp : 0<p) (z : ℕ→ℕ)
    (shift : ℕ) (fit : Fits k 2 0 (fun j => (z j:ℝ)))
    (hits : ∀ j<k, Bands (raw p (z j+shift))) :
    ∃ P : ℝ[X], P.natDegree≤2 ∧ ∀ j<k, (digit p (z j+shift):ℝ)=P.eval (j:ℝ) := by
  let y (j) := z j + shift
  let w (j) := y j / p
  have rep (j) : raw p (y j) = 18000*((z j+shift:ℕ)/(p:ℝ)-w j) := by
    have e : (y j%p:ℕ)+(p:ℝ)*(w j:ℕ) = y j := by exact_mod_cast Nat.mod_add_div (y j) p
    change 18000*((y j%p:ℕ):ℝ)/p = 18000*((y j:ℝ)/p-w j)
    field_simp
    linear_combination e
  have mod3 (j) (hj : j+3<k) : ∃ t : ℤ, raw p (y (j+3))-3*raw p (y (j+2))+
      3*raw p (y (j+1))-raw p (y j)=18000*t := by
    refine ⟨-(w (j+3):ℤ)+3*w (j+2)-3*w (j+1)+w j,?_⟩
    simp only [rep,Nat.cast_add,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_mul,
      Int.cast_ofNat,Int.cast_natCast]
    linear_combination (18000/(p:ℝ)) * third_zero z fit j hj
  obtain ⟨a,b,c,h⟩ := rectified_polynomial hk (fun j => raw p (y j)) hits mod3
  let P : ℝ[X] := C ((p:ℝ)/4500*a+p) + C ((p:ℝ)/4500*b)*X + C ((p:ℝ)/4500*c)*X^2
  refine ⟨P,?_,?_⟩
  · apply (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · apply (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; decide) ?_)
      exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  · intro j hj
    rw [digit_cast hp,show z j+shift=y j from rfl,h j hj]
    simp [P]
    ring

theorem finite_moduli {k n b N : ℕ} (hk : 11≤k) (hfit : N≤b^n)
    (p : Fin n→ℕ) (hp : ∀ i, 0<p i) (bounds : ∀ i, b≤p i ∧ p i≤2*b)
    (shape : ∀ i, ∃ q : ℕ, p i=18000*q+1) (hcop : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : Finset ℕ) (hsub : S⊆range (100*n*b^2+1)) (hS : Admits k 4 0 S) :
    ∃ A : Finset ℕ, A⊆range N ∧ Admits k 2 0 A ∧
      (N:ℝ)*S.card ≤ 2*(100*n*b^2+1:ℕ)*(3000/751:ℝ)^n*A.card := by
  classical
  let P := ∏ i,p i
  have hP : 0<P := prod_pos (fun i _ => hp i)
  have hNP : N≤P := by
    apply hfit.trans
    simpa [P] using Finset.prod_le_prod (s:=univ) (f:=fun _ : Fin n => b) (g:=p)
      (fun i _ => (bounds i).1)
  let X := Fintype.piFinset (fun i => alphabet (p i))
  let K := 100*n*b^2+1
  let energy (w : (i:Fin n) → Fin (p i)) := ∑ i, (digit (p i) (w i).val)^2
  have enlim (w) (_ : w∈X) : energy w < K := by
    have hd (i) : digit (p i) (w i).val≤10*b := by
      have hr := Nat.mod_lt (w i).val (hp i)
      have hu := (bounds i).2
      unfold digit
      split <;> omega
    calc
      _ ≤ ∑ _ : Fin n, (10*b)^2 := sum_le_sum fun i _ => Nat.pow_le_pow_left (hd i) 2
      _ = 100*n*b^2 := by simp; ring
      _ < K := Nat.lt_succ_self _
  obtain ⟨_,t,Y,hY,hy,hcount⟩ := Erdos142MaskedPacking.select_levels X S K 0
    (by dsimp [K]; omega) hsub (fun _ => 0) energy (by simp) enlim
  obtain ⟨shift,_,A,ha,hwords,hnum⟩ := exists_common_shift p hp hcop Y N
  refine ⟨A,ha,?_,?_⟩
  · intro z zfit hm
    have word (j) (hj : j<k) : natResidues p hp (z j+shift)∈Y := hwords _ (hm j hj)
    let x (j : ℕ) (i : Fin n) := digit (p i) (z j+shift)
    have levels (j) (hj : j<k) : ∃ v∈S, (∑ i,(x j i)^2)+K=t+v := by
      simpa only [energy,x,digit,natResidues,Nat.mod_mod] using (hy _ (word j hj)).2
    let v (j : ℕ) := if hj : j<k then (levels j hj).choose else 0
    have ok (j) (hj : j<k) : v j∈S ∧ (∑ i,(x j i)^2)+K=t+v j := by
      simpa only [v,hj,dite_true] using (levels j hj).choose_spec
    have reading (j) (hj : j<k) (i : Fin n) : Bands (raw (p i) (z j+shift)) := by
      have hz := (Fintype.mem_piFinset.mp (hY (word j hj))) i
      have hw : Bands (raw (p i) ((natResidues p hp (z j+shift) i).val)) := (mem_filter.mp hz).2
      simpa only [raw,natResidues,Nat.mod_mod] using hw
    choose U hU eqU using fun i => digit_polynomial hk (hp i) z shift zfit (fun j hj => reading j hj i)
    have coord (j) (hj : j<k) (i : Fin n) : (U i).eval (j:ℝ)=(x j i:ℝ) := (eqU i j hj).symm
    have level (j) (hj : j<k) : (∑ i,(x j i:ℝ)^2)+(K:ℝ)=t+v j := by
      exact_mod_cast (ok j hj).2
    have vf : Fits k 4 0 (fun j => (v j:ℝ)) := by
      apply energy_fit (D:=2) (s:=0) (by decide) U (fun _ => 0) hU (by simp) v ((K:ℝ)-t)
      intro j hj
      simp only [trajectory,eval_zero,mul_zero,add_zero,coord _ hj]
      linarith [level j hj]
    have fl : ∀ j<k, v j=v 0 := hS _ vf (fun j hj => (ok j hj).1)
    have rigid := ordinary_sphere (D:=2) (k:=k) (by omega) U hU
      (∑ i,(x 0 i:ℝ)^2) (fun j hj => by
        simp only [coord j hj]
        have hj' := level j hj
        rw [fl j hj] at hj'
        linarith [level 0 (by omega)])
    intro j hj
    have equal (i) : x j i=x 0 i := by
      have h : (x j i:ℝ)=x 0 i := by
        rw [← coord j hj,← coord 0 (by omega)]
        conv_lhs => rw [rigid i]
        conv_rhs => rw [rigid i]
        simp
      exact_mod_cast h
    let w (j : ℕ) (hj : j<k) : Fin P := ⟨z j,(mem_range.mp (ha (hm j hj))).trans_le hNP⟩
    have he : residueEquiv p hp hcop (w j hj) = residueEquiv p hp hcop (w 0 (by omega)) := by
      ext i
      have h : z j+shift ≡ z 0+shift [MOD p i] := digit_injective (shape i) (equal i)
      exact Nat.ModEq.add_right_cancel' shift h
    exact congrArg Fin.val ((residueEquiv p hp hcop).injective he)
  · have hcard : (P:ℝ) ≤ (3000/751:ℝ)^n*X.card := by
      have each (i) : (p i:ℝ) ≤ (3000/751:ℝ)*(alphabet (p i)).card := by
        obtain ⟨q,hq⟩ := shape i
        rw [hq]
        have hb : (4506:ℝ)*q+1 ≤ (alphabet (18000*q+1)).card := by exact_mod_cast alphabet_lower q
        push_cast
        linarith
      simpa [P,X,prod_mul_distrib,div_pow] using
        prod_le_prod₀ (s:=univ) (fun i _ => Nat.cast_nonneg (p i)) (fun i _ => each i)
    have size : (N:ℝ)*Y.card ≤ P*A.card := by exact_mod_cast hnum
    have countNat : X.card*S.card≤(2*K)*Y.card := by simpa using hcount
    have count : (X.card:ℝ)*S.card≤(2*K:ℕ)*Y.card := by exact_mod_cast countNat
    have final : (P:ℝ)*((N:ℝ)*S.card) ≤ (P:ℝ)*(2*(K:ℝ)*(3000/751:ℝ)^n*A.card) := calc
      _ ≤ ((3000/751:ℝ)^n*X.card)*(N*S.card) := by gcongr
      _ = (3000/751:ℝ)^n*N*(X.card*S.card) := by ring
      _ ≤ (3000/751:ℝ)^n*N*((2*K:ℕ)*Y.card) := by gcongr
      _ = (2*K*(3000/751:ℝ)^n)*(N*Y.card) := by push_cast; ring
      _ ≤ (2*K*(3000/751:ℝ)^n)*(P*A.card) := by gcongr
      _ = _ := by ring
    exact le_of_mul_le_mul_left final (by exact_mod_cast hP : 0<(P:ℝ))

/-- A degree-two to degree-four counting step with real radix 3000/751. -/
theorem eventually_quadratic {k : ℕ} (hk : 11≤k) :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ n N : ℕ, n^2≤b → N≤b^n → ∀ S : Finset ℕ,
      S⊆range (100*n*b^2+1) → Admits k 4 0 S →
      ∃ A : Finset ℕ, A⊆range N ∧ Admits k 2 0 A ∧
        (N:ℝ)*S.card ≤ 2*(100*n*b^2+1:ℕ)*(3000/751:ℝ)^n*A.card := by
  filter_upwards [eventually_prime_moduli 18000 (by decide)] with b hprime n N hn hfit S hsub hS
  obtain ⟨p,hp,hcop⟩ := hprime n hn
  exact finite_moduli hk hfit p (fun i => Nat.zero_lt_of_lt (hp i).1)
    (fun i => ⟨(hp i).1.le,(hp i).2.1⟩) (fun i => (hp i).2.2.2) hcop S hsub hS

end Erdos142QuadraticPacking
