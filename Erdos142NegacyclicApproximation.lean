import Erdos142FourierIncrement
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Independent approximation of an arbitrary list of angles by the iterates
of multiplication by b on ℤ/(b^m+1), with error independent of m. -/
noncomputable section
namespace Erdos142NegacyclicApproximation
open Finset Erdos142FourierIncrement
open scoped Classical

private lemma phase_add (u v : ℝ) : phase (u+v)=phase u*phase v := by
  simp [phase,add_mul,Complex.exp_add]

lemma phase_lipschitz (u v : ℝ) : ‖phase u-phase v‖≤2*Real.pi*|u-v| := by
  have de : phase u-phase v=phase v*(phase (u-v)-1) := by
    rw [mul_sub,←phase_add,add_sub_cancel,mul_one]
  rw [de,norm_mul,norm_phase,one_mul]
  have eq : phase (u-v)=Complex.exp (Complex.I*(((u-v)*(2*Real.pi):ℝ):ℂ)) := by
    unfold phase; push_cast; ring_nf
  rw [eq]
  simpa [Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos,mul_comm] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x:=(u-v)*(2*Real.pi))

lemma phase_arg (z : ℂ) (hz : ‖z‖=1) : phase (z.arg/(2*Real.pi))=z := by
  have eq : ((z.arg/(2*Real.pi):ℝ):ℂ)*(2*Real.pi*Complex.I)=z.arg*Complex.I := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  unfold phase
  rw [eq]
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

private def running (b : ℕ) (a : ℕ→ℤ) : ℕ→ℤ
  | 0 => 0
  | j+1 => b*running b a j+a j

/-- The center is constructed by rounding the differences b*t_j-t_(j+1)
with the antiperiodic boundary value t_m=-t_0. -/
theorem approximate {b m : ℕ} (hb : 2≤b) (hm : 0 < m) (θ : Fin m→ℂ)
    (unit : ∀ i, ‖θ i‖=1) :
    ∃ x : ZMod (b^m+1), ∀i : Fin m,
      ‖ZMod.stdAddChar ((b:ZMod (b^m+1))^i.val*x)-θ i‖ ≤ Real.pi/((b:ℝ)-1) := by
  let t₀ := (θ ⟨0,hm⟩).arg/(2*Real.pi)
  let t (j : ℕ) := if h:j < m then (θ ⟨j,h⟩).arg/(2*Real.pi) else -t₀
  let a (j : ℕ) := round ((b:ℝ)*t j-t (j+1))
  let P := running b a
  let u := (P m:ℝ)/((b:ℝ)^m+1)
  let y (j : ℕ) := (b:ℝ)^j*u-P j
  let e (j : ℕ) := y j-t j
  have qpos : 0<(b:ℝ)^m+1 := by positivity
  have endp : y m= -y 0 := by
    dsimp [y,u,P,running]
    field_simp
    ring
  have close : e m= -e 0 := by
    have tzero : t 0=t₀ := by simp [t,t₀,hm]
    have tend : t m= -t₀ := by simp [t]
    dsimp [e]
    rw [endp,tend,tzero]
    ring
  have step (j : ℕ) : |(b:ℝ)*e j-e (j+1)| ≤ 1/2 := by
    have eq : (b:ℝ)*e j-e (j+1) = -((b:ℝ)*t j-t (j+1)-a j) := by
      dsimp only [e,y,P,running]
      push_cast
      rw [pow_succ]
      ring
    rw [eq,abs_neg]
    exact abs_sub_round _
  obtain ⟨i,hi,best⟩ := (range m).exists_max_image (fun j => |e j|) (nonempty_range_iff.mpr hm.ne')
  have next : |e (i+1)| ≤ |e i| := by
    by_cases h : i+1 < m
    · exact best _ (mem_range.mpr h)
    · have eq : i+1=m := by have := mem_range.mp hi; omega
      rw [eq,close,abs_neg]
      exact best _ (mem_range.mpr hm)
  have bound : (b:ℝ)*|e i| ≤ 1/2+|e i| := calc
    _ = |(b:ℝ)*e i| := by rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤b by positivity)]
    _ = |((b:ℝ)*e i-e (i+1))+e (i+1)| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le ..).trans (add_le_add (step i) next)
  have bp : 0<(b:ℝ)-1 := by apply sub_pos.mpr; exact_mod_cast (by omega : 1<b)
  have maxerr : |e i| ≤ (1/2)/((b:ℝ)-1) := (le_div_iff₀ bp).mpr (by linarith)
  refine ⟨(P m:ZMod (b^m+1)),fun j=>?_⟩
  have tty : phase (t j.val)=θ j := by simpa [t,j.isLt] using phase_arg (θ j) (unit j)
  have zy : ZMod.stdAddChar ((b:ZMod (b^m+1))^j.val*(P m:ZMod (b^m+1)))=phase (y j.val) := by
    have eq : (b:ℝ)^j.val*u = y j.val+(P j.val:ℝ) := by simp [y]
    have pe : phase (y j.val) = phase ((b:ℝ)^j.val*u) := by
      rw [eq,phase_add]
      simp [phase]
    rw [pe]
    have char := ZMod.stdAddChar_coe (N:=b^m+1) ((b:ℤ)^j.val*P m)
    push_cast at char
    rw [char]
    dsimp [phase,u]
    push_cast
    congr 1
    ring
  rw [zy,←tty]
  apply (phase_lipschitz _ _).trans
  change 2*Real.pi*|e j.val| ≤ _
  have err := (best j.val (mem_range.mpr j.isLt)).trans maxerr
  calc
    _ ≤ 2*Real.pi*((1/2)/((b:ℝ)-1)) := mul_le_mul_of_nonneg_left err (by positivity)
    _ = _ := by ring



theorem radix_half_turn {b m : ℕ} :
    (b : ZMod (b^m+1))^m = -1 := by
  have z : ((b^m+1 : ℕ):ZMod (b^m+1))=0 := ZMod.natCast_self ..
  push_cast at z
  linear_combination z

theorem radix_primitive {b m : ℕ} (hb : 2≤b) (hm : 0 < m) :
    IsPrimitiveRoot (b : ZMod (b^m+1)) (2*m) := by
  let g : ZMod (b^m+1) := b
  have pos : 0<2*m := by omega
  have tor : g^(2*m)=1 := by
    rw [mul_comm,pow_mul]
    change ((b:ZMod (b^m+1))^m)^2=1
    rw [radix_half_turn]; ring
  have div := orderOf_dvd_of_pow_eq_one tor
  have dp := Nat.pos_of_dvd_of_pos div pos
  have order : orderOf g=2*m := by
    by_contra ne
    obtain ⟨k,hk⟩ := div
    have k2 : 2≤k := by
      by_contra! bad
      interval_cases k <;> simp_all
    have half : orderOf g ≤ m := by
      have bnd := Nat.mul_le_mul_left (orderOf g) k2
      omega
    have small : b^orderOf g < b^m+1 := by
      have := Nat.pow_le_pow_right (by omega : 0<b) half
      omega
    have big : 1<b^orderOf g := one_lt_pow₀ (by omega) dp.ne'
    have val := congrArg ZMod.val (pow_orderOf_eq_one g)
    dsimp only [g] at val
    rw [←Nat.cast_pow,ZMod.val_natCast_of_lt small,ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by have := pow_pos (by omega : 0<b) m; omega)] at val
    omega
  rw [←order]
  exact IsPrimitiveRoot.orderOf _

end Erdos142NegacyclicApproximation
