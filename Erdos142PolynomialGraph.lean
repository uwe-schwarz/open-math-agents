import Erdos142QuarticGraph
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Lagrange

/-! Polynomial models and the modular parabola at the twice-degree endpoint. -/
noncomputable section
namespace Erdos142PolynomialGraph
open Polynomial Finset

def model {F : Type*} [Field F] (k D : ℕ) (u : ℕ→F) : Prop :=
  ∃p : F[X], p.natDegree≤D ∧ ∀j<k, p.eval (j:F)=u j

private def weight (m i : ℕ) : ℤ := (-1:ℤ)^(m-i)*(m.choose i:ℤ)

private def delta {F : Type*} [CommRing F] (m : ℕ) (u : ℕ→F) (j : ℕ) : F :=
  ∑ i∈range (m+1), (weight m i:F)*u (j+i)

private theorem annihilates {F : Type*} [Field F] {D : ℕ} (p : F[X]) (hp : p.natDegree≤D) (j : ℕ) :
    delta (D+1) (fun i => p.eval (i:F)) j=0 := by
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (show p.natDegree<D+1 by omega)) (j:F)
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa only [delta,weight,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
    Nat.cast_add,nsmul_one,zsmul_eq_mul,Pi.zero_apply] using h

private theorem model_iff {F : Type*} [Field F] {D k : ℕ} (_hk : D<k) (u : ℕ→F)
    (inj : Set.InjOn (fun i : ℕ => (i:F)) (range (D+1))) :
    model k D u ↔ ∀j, j+(D+1)<k → delta (D+1) u j=0 := by
  classical
  constructor
  · rintro ⟨p,hp,ev⟩ j hj
    have h := annihilates p hp j
    rw [←h]
    exact sum_congr rfl (fun i hi => congrArg (fun y => (weight (D+1) i:F)*y)
      (ev _ (by have := mem_range.mp hi; omega)).symm)
  · intro recu
    let p := Lagrange.interpolate (range (D+1)) (fun i : ℕ => (i:F)) u
    have hp : p.natDegree≤D := by
      by_cases z : p=0
      · simp [z]
      have h := Lagrange.degree_interpolate_lt u inj
      change p.degree<↑(range (D+1)).card at h
      simp only [card_range] at h
      exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt z).mpr h)
    refine ⟨p,hp,?_⟩
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      by_cases small : t<D+1
      · exact Lagrange.eval_interpolate_at_node u inj (mem_range.mpr small)
      let j := t-(D+1)
      have eq : j+(D+1)=t := by dsimp [j]; omega
      have hp0 := annihilates p hp j
      have hu0 := recu j (eq ▸ ht)
      simp only [delta,sum_range_succ (n:=D+1),weight,Nat.sub_self,pow_zero,
        Nat.choose_self,Nat.cast_one,mul_one,Int.cast_one,one_mul,eq] at hp0 hu0
      have pref : (∑ i∈range (D+1), (((-1:ℤ)^(D+1-i)*(D+1).choose i:ℤ):F)*
          p.eval ((j+i:ℕ):F))=∑ i∈range (D+1), (((-1:ℤ)^(D+1-i)*(D+1).choose i:ℤ):F)*u (j+i) :=
        sum_congr rfl (fun i hi => by rw [ih _ (by have := mem_range.mp hi; omega) (by have := mem_range.mp hi; omega)])
      rw [pref] at hp0
      linear_combination hp0-hu0

private def isum (m : ℕ) (u : ℕ→ℕ) (j : ℕ) : ℤ :=
  ∑ i∈range (m+1), weight m i*(u (j+i):ℤ)

private theorem cast_isum {F : Type*} [CommRing F] (m : ℕ) (u : ℕ→ℕ) (j : ℕ) :
    (isum m u j:F)=delta m (fun i => (u i:F)) j := by
  simp only [isum,delta,Int.cast_sum,Int.cast_mul,Int.cast_natCast]

private theorem inj_nodes {P d : ℕ} [Fact P.Prime] (hd : d≤P) :
    Set.InjOn (fun i : ℕ => (i:ZMod P)) (range d) := by
  intro i hi j hj eq
  have iP := (mem_range.mp hi).trans_le hd
  have jP := (mem_range.mp hj).trans_le hd
  simpa only [ZMod.val_natCast_of_lt iP,ZMod.val_natCast_of_lt jP] using congrArg ZMod.val eq

theorem mod_of_real {D k P : ℕ} [Fact P.Prime] (hk : D<k) (hp : D<P) (u : ℕ→ℕ)
    (hr : model k D (fun i => (u i:ℝ))) : model k D (fun i => (u i:ZMod P)) := by
  apply (model_iff hk _ (inj_nodes (by omega))).mpr
  have recu := (model_iff hk _ (fun i _ j _ e => by change (i:ℝ)=(j:ℝ) at e; exact_mod_cast e)).mp hr
  intro j hj
  have z : isum (D+1) u j=0 := by
    have h := recu j hj
    rw [←cast_isum] at h
    exact_mod_cast h
  rw [←cast_isum,z,Int.cast_zero]

theorem real_of_mod {D k P : ℕ} [Fact P.Prime] (hk : D<k) (hp : D<P) (u : ℕ→ℕ)
    (small : ∀i<k, 2^(D+1)*u i<P) (hf : model k D (fun i => (u i:ZMod P))) :
    model k D (fun i => (u i:ℝ)) := by
  apply (model_iff hk _ (fun i _ j _ e => by change (i:ℝ)=(j:ℝ) at e; exact_mod_cast e)).mpr
  have recu := (model_iff hk _ (inj_nodes (by omega))).mp hf
  obtain ⟨v,hv,hle⟩ := (range k).exists_max_image u (nonempty_range_iff.mpr (by omega))
  intro j hj
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp
    ((cast_isum (F:=ZMod P) (D+1) u j).trans (recu j hj))
  have bd := Erdos142PolynomialSlab.bound_stencil (m:=D+1) (fun i => (u (j+i):ℝ)) (u v) (by
    intro i hi
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hle _ (mem_range.mpr (by omega)))
  have cast : (isum (D+1) u j:ℝ)=Erdos142PolynomialSlab.stencil (D+1) (fun i => (u (j+i):ℝ)) := by
    simp only [isum,Erdos142PolynomialSlab.stencil,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
    rfl
  rw [←cast] at bd
  have sb : |isum (D+1) u j|<(P:ℤ) := by
    exact_mod_cast bd.trans_lt (by exact_mod_cast small v (mem_range.mp hv) :
      (2:ℝ)^(D+1)*(u v:ℝ)<P)
  have zero : isum (D+1) u j=0 := by
    by_contra nz
    have d : (P:ℤ) ∣ |isum (D+1) u j| := (dvd_abs _ _).mpr dv
    exact (not_le_of_gt sb) (Int.le_of_dvd (abs_pos.mpr nz) d)
  rw [←cast_isum,zero,Int.cast_zero]

/-- The only full-degree model whose square has degree at most D on the
2D nodes is an affine copy of any one such full-degree model. -/
theorem classification {F : Type*} [Field F] [NeZero (2:F)] {D : ℕ} (hD : 0<D)
    (x : Fin (2*D)→F) (hinj : Function.Injective x) (p q h r : F[X])
    (dp : p.natDegree≤D) (dq : q.natDegree≤D) (dh : h.natDegree=D) (dr : r.natDegree≤D)
    (eqp : ∀i, (p.eval (x i))^2=q.eval (x i)) (eqh : ∀i, (h.eval (x i))^2=r.eval (x i)) :
    p.natDegree≤D/2 ∨ ∃ a b : F, a≠0 ∧ p=C a*h+C b := by
  classical
  by_cases short : p.natDegree<D
  · left
    have e : p^2=q := eq_of_natDegree_lt_card_of_eval_eq _ _ hinj
      (fun i => by simpa only [eval_pow] using eqp i)
      (by simp only [natDegree_pow,Fintype.card_fin]; omega)
    have deg := congrArg natDegree e
    rw [natDegree_pow] at deg
    omega
  · have pD : p.natDegree=D := by omega
    have pn : p≠0 := by intro z; simp [z] at pD; omega
    have hn : h≠0 := by intro z; simp [z] at dh; omega
    let a := p.leadingCoeff/h.leadingCoeff
    have pa : a≠0 := div_ne_zero (leadingCoeff_ne_zero.mpr pn) (leadingCoeff_ne_zero.mpr hn)
    let g := C a*h
    have gn : g≠0 := mul_ne_zero (C_ne_zero.mpr pa) hn
    have gd : g.natDegree=D := by simp [g,natDegree_C_mul pa,dh]
    have gl : g.leadingCoeff=p.leadingCoeff := by
      simp [g,a,leadingCoeff_mul,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hn)]
    have pgs : (p-g).natDegree<D := by
      by_cases zero : p-g=0
      · simpa [zero] using hD
      apply (natDegree_lt_iff_degree_lt zero).mpr
      rw [← pD,← degree_eq_natDegree pn]
      exact degree_sub_lt_left (by rw [degree_eq_natDegree pn,degree_eq_natDegree gn,pD,gd]) pn gl.symm
    have plus : (p+g).natDegree=D := by
      have hcoeff : (p+g).coeff D≠0 := by
        rw [coeff_add,←pD,coeff_natDegree,pD,←gd,coeff_natDegree,gl,←two_mul]
        exact mul_ne_zero (NeZero.ne _) (leadingCoeff_ne_zero.mpr pn)
      exact le_antisymm ((natDegree_add_le _ _).trans (max_le dp gd.le)) (le_natDegree_of_ne_zero hcoeff)
    let L := (p-g)*(p+g)
    let R := q-C (a^2)*r
    have ldeg : L.natDegree<2*D := (natDegree_mul_le).trans_lt (by omega)
    have rdeg : R.natDegree≤D := (natDegree_sub_le _ _).trans (max_le dq ((natDegree_C_mul_le _ _).trans dr))
    have same : L=R := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ hinj
      · intro i
        simp only [L,R,g,eval_mul,eval_add,eval_sub,eval_C,←eqp i,←eqh i]
        ring
      · simp only [Fintype.card_fin]; omega
    have eq0 : (p-g).natDegree=0 := by
      by_cases z : p-g=0
      · simp [z]
      have nz : p+g≠0 := by intro z; simp [z] at plus; omega
      have hle : L.natDegree≤D := same ▸ rdeg
      change ((p-g)*(p+g)).natDegree≤D at hle
      rw [natDegree_mul z nz,plus] at hle
      omega
    right
    exact ⟨a,(p-g).coeff 0,pa,by
      have e := eq_C_of_natDegree_eq_zero eq0
      change p=g+_
      linear_combination e⟩

open Erdos142FlexibleRadix
private def digits (P x : ℕ) : Fin 2→ℕ := ![x,x^2%P]

/-- A mask for the lower-degree branch and the one exceptional shape
packs into an ordinary integer set avoiding degree-D trajectories. -/
theorem pack {D k P : ℕ} [Fact P.Prime] [NeZero (2:ZMod P)] (hD : 0<D) (hk : 2*D≤k)
    (hp : 2*D<P) (H R : (ZMod P)[X]) (dH : H.natDegree=D) (dR : R.natDegree≤D)
    (shape : ∀i:Fin (2*D), (H.eval (i.val:ZMod P))^2=R.eval (i.val:ZMod P))
    {U : Finset ℕ} (small : ∀ x∈U, 2^(D/2+1)*x<P) (child : Admits (2*D) (D/2) 0 U)
    (avoid : ∀a b:ZMod P, a≠0 → ¬∀i:Fin (2*D), ∃x∈U, (x:ZMod P)=a*H.eval (i.val:ZMod P)+b) :
    ∃A : Finset ℕ, A⊆range ((2^D*P)^2) ∧ Admits k D 0 A ∧ A.card=U.card := by
  classical
  let B := 2^D*P
  let enc (x : ℕ) := Behrend.map B (digits P x)
  have PB : P≤B := Nat.le_mul_of_pos_left _ (by positivity)
  have xP (x) (hx : x∈U) : x<P :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans_lt (small x hx)
  have box (x) (hx : x∈U) : digits P x∈Behrend.box 2 P := by
    apply Behrend.mem_box.mpr
    intro i
    fin_cases i
    · exact xP x hx
    · exact Nat.mod_lt _ (by omega)
  have formula (x : ℕ) : enc x=x+x^2%P*B := by simp [enc,Behrend.map,Fin.sum_univ_two,digits,mul_comm]
  have inj : Set.InjOn enc U := by
    intro x hx y hy he
    simpa only [formula,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ((xP x hx).trans_le PB),
      Nat.mod_eq_of_lt ((xP y hy).trans_le PB)] using congrArg (fun a : ℕ => a%B) he
  refine ⟨U.image enc,?_,?_,card_image_of_injOn inj⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    apply mem_range.mpr
    rw [formula]
    calc
      x+x^2%P*B < B+x^2%P*B := Nat.add_lt_add_right ((xP x hx).trans_le PB) _
      _ = (x^2%P+1)*B := by ring
      _ ≤ B*B := Nat.mul_le_mul_right _ ((Nat.succ_le_of_lt (Nat.mod_lt _ (by omega))).trans PB)
      _ = _ := (pow_two B).symm
  · intro z fits member
    have wit (j : ℕ) : ∃x:ℕ, j<k → x∈U ∧ enc x=z j := by
      by_cases hj : j<k
      · obtain ⟨x,hx,he⟩ := mem_image.mp (member j hj)
        exact ⟨x,fun _ => ⟨hx,he⟩⟩
      · exact ⟨0,fun e => (hj e).elim⟩
    choose w hw using wit
    obtain ⟨p,q,dp,dq,ev⟩ := lift_digits (D:=D) (a:=0) (s:=0) (n:=2) le_rfl (by omega : 0<P)
      (fun j => digits P (w j)) z fits (fun j hj => box _ (hw j hj).1)
      (fun j hj => by simpa [radix_plain D hD,enc,B] using (hw j hj).2)
    have coord (i : Fin 2) : model (2*D) D (fun j => (digits P (w j) i:ZMod P)) := by
      apply mod_of_real (by omega) (by omega)
      refine ⟨p i,dp i,?_⟩
      have q0 : q i=0 := by simpa using dq i
      intro j hj
      simpa only [Erdos142PolynomialShell.trajectory,q0,eval_zero,mul_zero,add_zero] using
        (ev j (by omega) i).symm
    obtain ⟨f,df,fe⟩ := coord 0
    obtain ⟨g,dg,ge⟩ := coord 1
    change ∀j<2*D, f.eval (j:ZMod P)=(w j:ZMod P) at fe
    have sq (i : Fin (2*D)) : f.eval (i.val:ZMod P)^2=g.eval (i.val:ZMod P) := by
      rw [fe _ i.isLt,ge _ i.isLt]
      change ((w i.val:ZMod P)^2)=(((w i.val)^2%P:ℕ):ZMod P)
      simp
    have injn : Function.Injective (fun i : Fin (2*D) => (i.val:ZMod P)) := by
      intro i j e
      exact Fin.ext (inj_nodes hp.le (mem_range.mpr i.isLt) (mem_range.mpr j.isLt) e)
    rcases classification hD _ injn f g H R df dg dH dR sq shape with low|⟨a,b,ha,aff⟩
    · have realmod := real_of_mod (D:=D/2) (k:=2*D) (P:=P) (by omega) (by omega) w
        (fun j hj => small _ (hw j (by omega)).1) ⟨f,low,fe⟩
      obtain ⟨u,du,ue⟩ := realmod
      have flat := child w ⟨u,0,du,by simp,fun j hj => by simpa using (ue j hj).symm⟩
        (fun j hj => (hw j (by omega)).1)
      change ∀j<2*D, w j=w 0 at flat
      obtain ⟨F,Q,dF,dQ,vals⟩ := fits
      have Q0 : Q=0 := by simpa using dQ
      simp only [Q0,eval_zero,mul_zero,add_zero] at vals
      let g := F-C (z 0:ℝ)
      have dg : g.natDegree≤D := (natDegree_sub_le _ _).trans (max_le dF (by simp))
      have gz : g=0 := by
        apply Erdos142PolynomialShell.zero_of_initial ((Erdos142InnerPolynomial.degree_lt_succ_iff g D).mpr dg)
        intro j hj
        have eq : z j=z 0 := by rw [←(hw j (by omega)).2,flat j (by omega),(hw 0 (by omega)).2]
        simp only [g,eval_sub,eval_C,←vals j (by omega),eq,sub_self]
      have const : F=C (z 0:ℝ) := sub_eq_zero.mp gz
      change ∀j<k, z j=z 0
      intro j hj
      have val := vals j hj
      rw [const,eval_C] at val
      exact_mod_cast val
    · exfalso
      apply avoid a b ha
      intro i
      refine ⟨w i.val,(hw _ (i.isLt.trans_le hk)).1,?_⟩
      simp only [←fe _ i.isLt,aff,eval_add,eval_mul,eval_C]

end Erdos142PolynomialGraph
