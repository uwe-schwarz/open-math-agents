import Erdos142QuarticEquation
import Mathlib.NumberTheory.Bertrand

/-! The modular parabola test for quartic integer trajectories. -/
noncomputable section
namespace Erdos142QuarticGraph

def fifth {F : Type*} [CommRing F] (u : ℕ→F) (j : ℕ) : F :=
  -u j+5*u (j+1)-10*u (j+2)+10*u (j+3)-5*u (j+4)+u (j+5)

def third {F : Type*} [CommRing F] (u : ℕ→F) (j : ℕ) : F :=
  -u j+3*u (j+1)-3*u (j+2)+u (j+3)

private def value {F : Type*} [CommRing F] (a b c d e : F) (j : ℕ) : F :=
  let y := 2*(j:F)-7
  a*(y^4-42*y^2)+b*y^3+c*y^2+d*y+e

private theorem expansion {F : Type*} [CommRing F] (u : ℕ→F)
    (h : ∀j<3, fifth u j=0) :
    ∃a b c d e:F, ∀j<8, 384*u j=value a b c d e j := by
  let a := u 0-4*u 1+6*u 2-4*u 3+u 4
  let b := 8*u 0-40*u 1+72*u 2-56*u 3+16*u 4
  let c := 56*u 0-248*u 1+456*u 2-392*u 3+128*u 4
  let d := -(8*u 0)+40*u 1-72*u 2-136*u 3+176*u 4
  let e := -(15*u 0)+84*u 1-210*u 2+420*u 3+105*u 4
  refine ⟨a,b,c,d,e,?_⟩
  intro j hj
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  norm_num only [fifth,Nat.reduceAdd] at h0 h1 h2
  interval_cases j <;> simp only [value,a,b,c,d,e,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
  all_goals try ring1
  · linear_combination 384*h0
  · linear_combination 384*h1+1920*h0
  · linear_combination 384*h2+1920*h1+5760*h0

/-- If a sequence and its square are both quartic on eight consecutive samples
in sufficiently large characteristic, it is quadratic or contains a genuine
three-term arithmetic progression at indices 0, 3, 1. -/
theorem classification {P : ℕ} [Fact P.Prime] (hP : 645120<P) (u : ℕ→ZMod P)
    (hu : ∀j<3, fifth u j=0) (hs : ∀j<3, fifth (fun i => u i^2) j=0) :
    (∀j<5, third u j=0) ∨ (u 0+u 1=2*u 3 ∧ u 0≠u 3) := by
  have nz (k : ℕ) (pos : 0<k) (small : k≤645120) : (k:ZMod P)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt pos (by omega)
  obtain ⟨a,b,c,d,e,eval⟩ := expansion u hu
  let v := value a b c d e
  have s (j : ℕ) (hj : j<3) : fifth (fun i => (v i)^2) j=0 := by
    simp only [fifth,v,←eval _ (by omega : j<8),←eval _ (by omega : j+1<8),
      ←eval _ (by omega : j+2<8),←eval _ (by omega : j+3<8),
      ←eval _ (by omega : j+4<8),←eval _ (by omega : j+5<8)]
    have h := hs j hj
    dsimp [fifth] at h
    linear_combination 384^2*h
  have s0 := s 0 (by decide)
  have s1 := s 1 (by decide)
  have s2 := s 2 (by decide)
  simp only [fifth,v,value,Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] at s0 s1 s2
  have hab : (645120:ZMod P)*(2*a*b)=0 := by linear_combination s0-2*s1+s2
  have hac : (92160:ZMod P)*(b^2+2*a*c)=0 := by linear_combination -s0+s2
  have had : (92160:ZMod P)*(2*a*d+2*b*c-84*a*b)=0 := by linear_combination -5*s0+34*s1-5*s2
  have eq1 := (mul_eq_zero.mp hab).resolve_left (nz 645120 (by decide) (by decide))
  have eq2 := (mul_eq_zero.mp hac).resolve_left (nz 92160 (by decide) (by decide))
  have eq3 := (mul_eq_zero.mp had).resolve_left (nz 92160 (by decide) (by decide))
  have n2 : (2:ZMod P)≠0 := nz 2 (by decide) (by decide)
  have n384 : (384:ZMod P)≠0 := nz 384 (by decide) (by decide)
  by_cases ha : a=0
  · subst a
    simp only [mul_zero,zero_mul,add_zero] at eq2
    have hb : b=0 := pow_eq_zero_iff (by decide) |>.mp eq2
    subst b
    left
    intro j hj
    have h0 := eval j (by omega)
    have h1 := eval (j+1) (by omega)
    have h2 := eval (j+2) (by omega)
    have h3 := eval (j+3) (by omega)
    apply (mul_eq_zero.mp (show 384*third u j=0 by
      simp only [value,zero_mul,zero_add,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h0 h1 h2 h3
      unfold third
      linear_combination -h0+3*h1-3*h2+h3)).resolve_left n384
  · have hb : b=0 := (mul_eq_zero.mp eq1).resolve_left (mul_ne_zero n2 ha)
    subst b
    simp only [zero_pow (by decide : 2≠0),zero_add,mul_zero,zero_mul,add_zero,sub_zero] at eq2 eq3
    have hc : c=0 := (mul_eq_zero.mp eq2).resolve_left (mul_ne_zero n2 ha)
    have hd : d=0 := (mul_eq_zero.mp eq3).resolve_left (mul_ne_zero n2 ha)
    subst c; subst d
    have h0 := eval 0 (by decide)
    have h1 := eval 1 (by decide)
    have h3 := eval 3 (by decide)
    simp only [value,zero_mul,add_zero,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at h0 h1 h3
    right
    constructor
    · exact (mul_eq_zero.mp (show 384*(u 0+u 1-2*u 3)=0 by
        linear_combination h0+h1-2*h3)).resolve_left n384 |> sub_eq_zero.mp
    · intro same
      rw [same] at h0
      have z : 384*a=0 := by linear_combination h3-h0
      exact ha ((mul_eq_zero.mp z).resolve_left n384)

open Polynomial Finset Erdos142FlexibleRadix

private theorem fifth_eval (p : ℝ[X]) (hp : p.natDegree≤4) (j : ℕ) :
    fifth (fun l => p.eval (l:ℝ)) j=0 := by
  simp only [fifth,eval_eq_sum_range' (n:=5) (by omega : p.natDegree<5),sum_range_succ,
    sum_range_zero,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

private theorem fits_of_third (u : ℕ→ℕ) (h : ∀j<5, third (fun i => (u i:ℝ)) j=0) :
    Fits 8 2 0 (fun i => (u i:ℝ)) := by
  have recurrence (j : ℕ) (hj : j+(3+0)<8) :
      (∑ t : Fin (3+0+1), (Erdos142PolynomialRecurrence.kernel 3 0).coeff t.val*(u (j+t.val):ℝ)) = 0 := by
    have he := h j (by omega)
    norm_num [kernel_coeff,coeffs_formula,Fin.sum_univ_succ,Finset.sum_range_succ,
      Nat.choose,Fin.succ,Fin.val_zero]
    simp only [third] at he
    linarith
  obtain ⟨p,q,hp,hq,hval⟩ :=
    (Erdos142PolynomialRecurrence.represents_iff_recurrence 3 0 8 (fun i => (u i:ℝ))).mpr recurrence
  exact ⟨p,q,(Erdos142InnerPolynomial.degree_lt_succ_iff p 2).mp hp,hq,hval⟩

private def digits (P x : ℕ) : Fin 2→ℕ := ![x,x^2%P]

/-- Pack each point of the modular parabola into two ordinary integer digits.
The short domain converts each resulting finite-field quadratic or midpoint
relation into the corresponding relation on integers. -/
theorem pack {k P : ℕ} [Fact P.Prime] (hp : 645120<P) (hk : 8≤k) {U : Finset ℕ}
    (sub : U⊆range (P/16)) (quad : Admits 8 2 0 U) (three : ThreeAPFree (U : Set ℕ)) :
    ∃ A : Finset ℕ, A⊆range ((16*P)^2) ∧ Admits k 4 0 A ∧ A.card=U.card := by
  classical
  let packOne (x : ℕ) := Behrend.map (16*P) (digits P x)
  have ppos : 0<P := by omega
  have small (x) (hx : x∈U) : x<P/16 := mem_range.mp (sub hx)
  have box (x) (hx : x∈U) : digits P x ∈ Behrend.box 2 P := by
    apply Behrend.mem_box.mpr
    intro i
    fin_cases i
    · exact (small x hx).trans_le (Nat.div_le_self _ _)
    · exact Nat.mod_lt _ ppos
  have size (x : ℕ) : packOne x=x+x^2%P*(16*P) := by
    simp [packOne,Behrend.map,Fin.sum_univ_two,digits,mul_comm]
  have inj : Set.InjOn packOne U := by
    intro x hx y hy he
    have eq := congrArg (fun a : ℕ => a%(16*P)) he
    have sx := small x hx
    have sy := small y hy
    simpa only [size,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : x<16*P),
      Nat.mod_eq_of_lt (by omega : y<16*P)] using eq
  refine ⟨U.image packOne,?_,?_,card_image_of_injOn inj⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    apply mem_range.mpr
    rw [size]
    have sx := small x hx
    have hmod := Nat.mod_lt (x^2) ppos
    calc
      x+x^2%P*(16*P) < 16*P+x^2%P*(16*P) := Nat.add_lt_add_right (by omega) _
      _ = (x^2%P+1)*(16*P) := by ring
      _ ≤ P*(16*P) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (16*P)^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  · intro z fits member
    have wit (j : ℕ) : ∃ x : ℕ, j<k → x∈U ∧ packOne x=z j := by
      by_cases hj : j<k
      · obtain ⟨x,hx,he⟩ := mem_image.mp (member j hj)
        exact ⟨x,fun _ => ⟨hx,he⟩⟩
      · exact ⟨0,fun e => (hj e).elim⟩
    choose w hw using wit
    have hit (j : ℕ) (hj : j<k) := (hw j hj).1
    have packw (j : ℕ) (hj : j<k) := (hw j hj).2
    have hd := lift_digits (a:=0) (s:=0) (D:=4) (n:=2) (b:=P) le_rfl ppos
      (fun j => digits P (w j)) z fits (fun j hj => box _ (hit j hj))
      (fun j hj => by simpa [radix_plain 4 (by decide),packOne] using packw j hj)
    obtain ⟨p,q,hp',hq,hval⟩ := hd
    have coord (i : Fin 2) (j : ℕ) (hj : j<k) :
        (digits P (w j) i:ℝ)=(p i).eval (j:ℝ) := by
      have q0 : q i=0 := by simpa using hq i
      simpa [Erdos142PolynomialShell.trajectory,q0] using hval j hj i
    have mod5 (i : Fin 2) (j : ℕ) (hj : j<3) :
        fifth (fun t => (digits P (w t) i:ZMod P)) j=0 := by
      let x (t:ℕ) := digits P (w t) i
      have val (t) (ht : t<k) : (x t:ℝ)=(p i).eval (t:ℝ) := coord i t ht
      have re := fifth_eval (p i) (hp' i) j
      have eq : 5*x (j+1)+10*x (j+3)+x (j+5)=x j+10*x (j+2)+5*x (j+4) := by
        exact_mod_cast (show 5*(x (j+1):ℝ)+10*x (j+3)+x (j+5)=x j+10*x (j+2)+5*x (j+4) by
          rw [val _ (by omega),val _ (by omega),val _ (by omega),val _ (by omega),
            val _ (by omega),val _ (by omega)]
          dsimp only [fifth] at re
          linarith)
      have cast := congrArg (fun m : ℕ => (m:ZMod P)) eq
      push_cast at cast
      change -((x j):ZMod P)+5*x (j+1)-10*x (j+2)+10*x (j+3)-5*x (j+4)+x (j+5)=0
      linear_combination cast
    have u5 (j) (hj : j<3) : fifth (fun t => (w t:ZMod P)) j=0 := mod5 0 j hj
    have sq5 (j) (hj : j<3) : fifth (fun t => (w t:ZMod P)^2) j=0 := by
      simpa only [digits,Matrix.cons_val_one,Matrix.cons_val_zero,ZMod.natCast_mod,
        Nat.cast_pow] using mod5 1 j hj
    have lim (j) (hj : j<8) : w j<P/16 := small _ (hit j (by omega))
    have faithful (x y : ℕ) (hx : x<P) (hy : y<P) (e : (x:ZMod P)=y) : x=y := by
      simpa only [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] using congrArg ZMod.val e
    have flat (j) (hj : j<8) : w j=w 0 := by
      rcases classification hp (fun t => (w t:ZMod P)) u5 sq5 with low|⟨mid,ne⟩
      · apply quad w (fits_of_third w ?_) (fun i hi => hit i (by omega)) j hj
        intro l hl
        have eq := low l hl
        simp only [third] at eq
        have e : (3*w (l+1)+w (l+3):ℕ)=w l+3*w (l+2) := by
          apply faithful
          · have := lim (l+1) (by omega)
            have := lim (l+3) (by omega)
            omega
          · have := lim l (by omega)
            have := lim (l+2) (by omega)
            omega
          · push_cast
            linear_combination eq
        dsimp only [third]
        have h := congrArg (fun a:ℕ => (a:ℝ)) e
        push_cast at h
        linarith
      · have h : w 0+w 1=w 3+w 3 := by
          apply faithful
          · have := lim 0 (by decide)
            have := lim 1 (by decide)
            omega
          · have := lim 3 (by decide)
            omega
          · push_cast
            linear_combination mid
        have same : w 0=w 3 := three (hit 0 (by omega)) (hit 3 (by omega)) (hit 1 (by omega)) h
        exact (ne (congrArg (fun x : ℕ => (x:ZMod P)) same)).elim
    obtain ⟨p',q',hp',hq',he⟩ := fits
    have q0 : q'=0 := by simpa using hq'
    simp only [q0,eval_zero,mul_zero,add_zero] at he
    let g := p'-C (z 0:ℝ)
    have deg : g.natDegree≤4 := (natDegree_sub_le _ _).trans (max_le hp' (by simp))
    have vanished : g=0 := by
      apply Erdos142PolynomialShell.zero_of_initial ((Erdos142InnerPolynomial.degree_lt_succ_iff g 4).mpr deg)
      intro j hj
      have eq : z j=z 0 := by rw [←packw j (by omega),flat j (by omega),packw 0 (by omega)]
      simp only [g,eval_sub,eval_C,←he j (by omega),eq,sub_self]
    have const : p'=C (z 0:ℝ) := sub_eq_zero.mp vanished
    change ∀j<k, z j=z 0
    intro j hj
    have val := he j hj
    rw [const,eval_C] at val
    exact_mod_cast val

end Erdos142QuarticGraph
