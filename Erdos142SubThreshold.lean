import Erdos142GeneralPacking
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Tactic

/-! For each fixed k, a finite chain of split intervals certifies a cardinality
increase at a rational dilation strictly below the two-interval threshold. -/
open Filter Finset
namespace Erdos142SubThreshold
open Erdos142General

def scales (d u : ℕ) : ℕ → ℕ × ℕ
  | 0 => (u,u)
  | j+1 =>
    let t := scales d u j
    (t.1+d*t.2, t.1+d*t.2+t.2+1)

private theorem ordered (d u j : ℕ) : (scales d u j).1 ≤ (scales d u j).2 := by
  cases j <;> simp only [scales] <;> omega

theorem multiples {k : ℕ} (hk : 3 ≤ k) (d n : ℕ) : r k (d*n) ≤ d*r k n := by
  induction d with
  | zero =>
    obtain ⟨A,sub,_,size⟩ := r_spec (by omega : 0<k) 0
    have h : A=∅ := subset_empty.mp (by simpa using sub)
    simp [←size,h]
  | succ d ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (r_add_le k _ _ (by omega)).trans (Nat.add_le_add_right ih _)

private theorem increment {d u v k : ℕ} (hd : d=k-2) (hk : 3 ≤ k) (hu : u ≤ v) (n : ℕ) :
    r k (v*n)-r k (u*n) ≤
      (v-u)*(r k ((u+d*v+v+1)*n)-r k ((u+d*v)*n)) := by
  let R := fun i => r k (i*n)
  let a := u+d*v
  let b := a+v+1
  let D := R b-R a
  have dp : 1 ≤ d := by omega
  have mono : Monotone R := fun _ _ h => r_mono k (Nat.mul_le_mul_right n h)
  have rd : R a+D=R b := Nat.add_sub_of_le (mono (by dsimp [b]; omega))
  have step (i : ℕ) (lo : u ≤ i) (hi : i<v) : R (i+1) ≤ R i+D := by
    have va : v ≤ a := by dsimp [a]; nlinarith only [Nat.mul_le_mul_right v dp]
    let w := a-i
    have iw : i+w=a := by dsimp [w]; omega
    have wv : w ≤ d*v := by dsimp [w,a]; omega
    have cover : R a ≤ R i+R w := by
      have hh := r_add_le k (i*n) (w*n) (by omega)
      rwa [←Nat.add_mul,iw] at hh
    have ww : w*n ≤ (k-2)*(v*n) := by simpa [hd,Nat.mul_assoc] using Nat.mul_le_mul_right n wv
    have pack := r_pack hk ((i+1)*n) (w*n) (v*n) (Nat.mul_le_mul_right n hi) ww
    rw [←Nat.add_mul,←Nat.add_mul,show i+1+w+v=b by dsimp [b]; omega] at pack
    change R (i+1)+R w ≤ R b at pack
    omega
  have telescope (l : ℕ) (hl : u+l ≤ v) : R (u+l) ≤ R u+l*D := by
    induction l with
    | zero => simp
    | succ l ih =>
      have next := step (u+l) (by omega) (by omega)
      have prev := ih (by omega)
      rw [Nat.succ_mul,show u+(l+1)=u+l+1 by omega]
      omega
  have total := telescope (v-u) (by omega)
  rw [Nat.add_sub_of_le hu] at total
  change R v-R u ≤ (v-u)*D
  omega

theorem height {k d : ℕ} (hk : 3 ≤ k) (hd : d=k-2) (u j : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, r k ((scales d u j).1*n) ≤ (d+1)^j*r k (u*n) +
      C*(r k ((scales d u j).2*n)-r k ((scales d u j).1*n)) := by
  induction j with
  | zero => exact ⟨0,fun _ => by simp [scales]⟩
  | succ j ih =>
    obtain ⟨C,hC⟩ := ih
    let a := (scales d u j).1
    let b := (scales d u j).2
    refine ⟨((d+1)*C+d)*(b-a),fun n => ?_⟩
    let D := r k ((a+d*b+b+1)*n)-r k ((a+d*b)*n)
    let e := r k (b*n)-r k (a*n)
    have small : e ≤ (b-a)*D := increment hd hk (ordered d u j) n
    have size : r k (a*n) ≤ (d+1)^j*r k (u*n)+C*e := hC n
    have eq : r k (a*n)+e=r k (b*n) :=
      Nat.add_sub_of_le (r_mono k (Nat.mul_le_mul_right n (ordered d u j)))
    have joined := r_add_le k (a*n) ((d*b)*n) (by omega)
    rw [←Nat.add_mul, Nat.mul_assoc] at joined
    have split := joined.trans (Nat.add_le_add_left (multiples hk d (b*n)) _)
    rw [←eq] at split
    change r k ((a+d*b)*n) ≤ (d+1)^(j+1)*r k (u*n)+(((d+1)*C+d)*(b-a))*D
    rw [pow_succ',Nat.mul_assoc ((d+1)*C+d)]
    calc
      _ ≤ (d+1)*((d+1)^j*r k (u*n))+((d+1)*C+d)*e := by
        nlinarith only [split,Nat.mul_le_mul_left (d+1) size]
      _ ≤ _ := by
        rw [Nat.mul_assoc (d+1)]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _

theorem pilot_lift {k m : ℕ} (hk : 3 ≤ k) (hm : 0<m) (n : ℕ) :
    rothNumberNat m*r k n ≤ r k ((2*m)*n) := by
  obtain ⟨S,sub,size,free⟩ := rothNumberNat_spec m
  rw [←size]
  apply r_modular_digits hk _ (by omega) S (sub.trans (range_mono (by omega)))
  intro x hx y hy z hz e
  have h₁ := mem_range.mp (sub hx)
  have h₂ := mem_range.mp (sub hy)
  have h₃ := mem_range.mp (sub hz)
  rw [Nat.mod_eq_of_lt (show x+z<2*m by omega),Nat.mod_eq_of_lt (show y+y<2*m by omega)] at e
  exact free hx hy hz e

private theorem eventual {k a b Q : ℕ} (hk : 3 ≤ k) (ap : 0<a) (qp : 0<Q)
    (step : ∀ n : ℕ, (Q+1)*r k (a*n) ≤ Q*r k (b*n)) :
    ∃ c : ℝ, 1<c ∧ ∀ᶠ N : ℕ in atTop, c*r k N ≤ r k (b*N/a) := by
  have hq : (0:ℝ)<Q := by exact_mod_cast qp
  have hr : 1<((Q+1:ℕ):ℝ)/Q := (lt_div_iff₀ hq).mpr (by push_cast; linarith)
  obtain ⟨c,hc,hc'⟩ := exists_between hr
  refine ⟨c,hc,?_⟩
  have gap : 0<((Q+1:ℕ):ℝ)-c*Q := sub_pos.mpr ((lt_div_iff₀ hq).mp hc')
  obtain ⟨M,hM⟩ := exists_nat_gt (((Q+1:ℕ):ℝ)*r k a/(((Q+1:ℕ):ℝ)-c*Q))
  filter_upwards [(r_tendsto k hk).eventually (eventually_ge_atTop M)] with N hN
  have large := (div_lt_iff₀ gap).mp (hM.trans_le (by exact_mod_cast hN : (M:ℝ) ≤ r k N))
  have hs := r_add_le k (a*(N/a)) (N%a) (by omega)
  rw [Nat.div_add_mod N a] at hs
  have sm := hs.trans (Nat.add_le_add_left (r_mono k (Nat.mod_lt N ap).le) _)
  have inner := step (N/a)
  have fit : b*(N/a) ≤ b*N/a := by
    apply (Nat.le_div_iff_mul_le ap).mpr
    calc
      _ = b*(a*(N/a)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le N a)
  have outer := inner.trans (Nat.mul_le_mul_left Q (r_mono k fit))
  have bound : (Q+1)*r k N ≤ Q*r k (b*N/a)+(Q+1)*r k a := by
    have mul := Nat.mul_le_mul_left (Q+1) sm
    rw [Nat.mul_add] at mul
    omega
  have realbound : ((Q+1:ℕ):ℝ)*r k N ≤ (Q:ℝ)*r k (b*N/a)+((Q+1:ℕ):ℝ)*r k a :=
    by exact_mod_cast bound
  apply le_of_mul_le_mul_right _ hq
  nlinarith only [large,realbound]

theorem growth_of_pilot {u j m d k : ℕ} (hk : 3 ≤ k) (hd : d=k-2)
    (hp : 0<(scales d u j).1) (mp : 0<m)
    (fit : 2*m*u ≤ (scales d u j).1) (pilot : (d+1)^j<rothNumberNat m) :
    ∃ c : ℝ, 1<c ∧ ∀ᶠ N : ℕ in atTop, c*r k N ≤ r k ((scales d u j).2*N/(scales d u j).1) := by
  let a := (scales d u j).1
  let b := (scales d u j).2
  obtain ⟨C,hC⟩ := height hk hd u j
  let Q := ((d+1)^j+1)*(C+1)
  apply eventual hk hp (show 0<Q by dsimp [Q]; positivity)
  intro n
  let X := r k (a*n)
  let D := r k (b*n)-X
  let Y := r k (u*n)
  have low : ((d+1)^j+1)*Y ≤ X := calc
    _ ≤ rothNumberNat m*Y := Nat.mul_le_mul_right _ pilot
    _ ≤ r k ((2*m)*(u*n)) := pilot_lift hk mp _
    _ ≤ X := r_mono k (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right n fit)
  have upper : X ≤ (d+1)^j*Y+C*D := hC n
  have yD : Y ≤ C*D := by nlinarith only [low,upper]
  have xD : X ≤ Q*D := calc
    _ ≤ (d+1)^j*(C*D)+C*D := upper.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ yD) _)
    _ = ((d+1)^j+1)*C*D := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ C))
  have eq : X+D=r k (b*n) :=
    Nat.add_sub_of_le (r_mono k (Nat.mul_le_mul_right n (ordered d u j)))
  change (Q+1)*X ≤ Q*r k (b*n)
  rw [←eq]
  nlinarith only [xD]

/-- A sphere in a base adapted to the two-step gain gives a strictly larger
choice count than the height factor. This proof needs only the finite
pigeonhole bound for spheres. -/
theorem pilot_powers {q L : ℕ} (qp : 0<q) (lq : q<L) : ∃ j m : ℕ,
    0<j ∧ 0<m ∧ 2*m ≤ L^j ∧ q^j<rothNumberNat m := by
  have qpos : (0:ℝ)<q := by exact_mod_cast qp
  have bigger : (1:ℝ)<(L:ℝ)/q := (one_lt_div qpos).mpr (by exact_mod_cast lq)
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (8:ℝ) bigger
  rw [div_pow] at hs
  have scale : 8*q^s ≤ L^s := by exact_mod_cast ((lt_div_iff₀ (pow_pos qpos s)).mp hs).le
  have sp : 0<s := by
    rcases Nat.eq_zero_or_pos s with h|h
    · rw [h] at scale
      norm_num at scale
    · exact h
  let B := 2*q^s
  let l := 2*B^2+2
  let t := 2*l
  have bp : 0<B := by dsimp [B]; positivity
  have tp : 0<t := by dsimp [t,l]; positivity
  have enough : t*B^2 < 2^t := calc
    _ < (l+1)^2 := by dsimp [t,l]; nlinarith
    _ ≤ (2^l)^2 := Nat.pow_le_pow_left (Nat.lt_pow_self (n:=l) (by decide : 1<2)) _
    _ = 2^t := by rw [←pow_mul]; dsimp [t]; ring_nf
  let m := (2*B-1)^t
  have mp : 0<m := by dsimp [m]; exact pow_pos (by omega) _
  refine ⟨s*t,m,Nat.mul_pos sp tp,mp,?_,?_⟩
  · change 2*(2*B-1)^t ≤ L^(s*t)
    calc
      _ ≤ 2^t*(2*B)^t := Nat.mul_le_mul
        (by simpa using Nat.pow_le_pow_right (by decide : 0<2) tp)
        (Nat.pow_le_pow_left (Nat.sub_le ..) _)
      _ = (4*B)^t := by rw [←mul_pow]; congr 1; ring
      _ ≤ L^(s*t) := by
        rw [pow_mul L s t]
        apply Nat.pow_le_pow_left _ _
        dsimp [B]
        omega
  · have wordcount : B^t=2^t*q^(s*t) := by dsimp [B]; rw [mul_pow, pow_mul q s t]
    have num : q^(s*t)*(t*B^2)<B^t := by
      rw [wordcount,Nat.mul_comm (2^t)]
      exact Nat.mul_lt_mul_of_pos_left enough (pow_pos qp _)
    have prec : ((q^(s*t):ℕ):ℝ)<((B^t:ℕ):ℝ)/((t*B^2:ℕ):ℝ) := by
      apply (lt_div_iff₀ (by positivity)).mpr
      exact_mod_cast num
    have lower := prec.trans_le (Behrend.bound_aux' t B)
    exact_mod_cast lower

theorem pilot_exists {d : ℕ} (dp : 0<d) : ∃ j m : ℕ, 0<j ∧ 0<m ∧
    2*m ≤ ((d+1)^2+d)^j ∧ (d+1)^(2*j)<rothNumberNat m := by
  obtain ⟨j,m,jp,mp,fit,count⟩ := pilot_powers
    (q:=(d+1)^2) (L:=(d+1)^2+d) (by positivity) (by omega)
  exact ⟨j,m,jp,mp,fit,by simpa only [pow_mul] using count⟩

private theorem depth_growth (d u j : ℕ) :
    ((d+1)^2+d)^j*u ≤ (scales d u (2*j)).1 := by
  induction j with
  | zero => simp [scales]
  | succ j ih =>
    let a := (scales d u (2*j)).1
    let b := (scales d u (2*j)).2
    have ab : a ≤ b := ordered d u _
    rw [Nat.mul_succ,pow_succ',Nat.mul_assoc]
    apply (Nat.mul_le_mul_left _ ih).trans
    change ((d+1)^2+d)*a ≤ (a+d*b)+d*(a+d*b+b+1)
    nlinarith only [Nat.mul_le_mul_left (d^2+2*d) ab,Nat.zero_le d]

private theorem depth_bounds (d u j : ℕ) :
    (scales d u j).1 ≤ (d+3)^j*(u+1) ∧ (scales d u j).2 ≤ (d+3)^j*(u+1) := by
  induction j with
  | zero => simp [scales]
  | succ j ih =>
    let a := (scales d u j).1
    let b := (scales d u j).2
    let S := (d+3)^j*(u+1)
    have ha : a ≤ S := ih.1
    have hb : b ≤ S := ih.2
    have hp : 0<S := by dsimp [S]; positivity
    rw [pow_succ',Nat.mul_assoc]
    change a+d*b ≤ (d+3)*S ∧ a+d*b+b+1 ≤ (d+3)*S
    constructor <;> nlinarith only [ha,hb,hp,Nat.mul_le_mul_left d hb]

private theorem quadratic_invariant (d u j : ℕ) :
    ((scales d u j).1+1)^2+d*((scales d u j).1+1)*(scales d u j).2 =
      d*((scales d u j).2)^2+(u+1)^2+d*u := by
  induction j with
  | zero => simp only [scales]; ring
  | succ j ih => simp only [scales]; nlinarith only [ih]

/-- At every fixed progression length there is a rational dilation below
the positive root of (k−2)λ(λ−1)=1 at which the integer extremum grows
by a uniform positive proportion at all sufficiently large lengths. -/
theorem below_threshold {k : ℕ} (hk : 3 ≤ k) : ∃ a b : ℕ,
    0<a ∧ a<b ∧ (k-2)*b*(b-a)<a^2 ∧
    ∃ c : ℝ, 1<c ∧ ∀ᶠ N : ℕ in atTop, c*r k N ≤ r k (b*N/a) := by
  let d := k-2
  have dp : 0<d := by dsimp [d]; omega
  obtain ⟨t,m,tp,mp,room,pilot⟩ := pilot_exists dp
  let j := 2*t
  let V := (d+3)^(j+1)
  let u := 2*V+4
  let a := (scales d u j).1
  let b := (scales d u j).2
  have up : 0<u := by dsimp [u]; positivity
  have fit : 2*m*u ≤ a := (Nat.mul_le_mul_right _ room).trans (depth_growth d u t)
  have ap : 0<a := lt_of_lt_of_le (by positivity : 0<2*m*u) fit
  have ab : a<b := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by dsimp [j]; positivity)
    dsimp only [a,b]
    rw [hz]
    simp only [scales]
    omega
  refine ⟨a,b,ap,ab,?_,growth_of_pilot hk rfl ap mp fit pilot⟩
  let S := (d+3)^j*(u+1)
  have bounds := depth_bounds d u j
  have ha : a ≤ S := bounds.1
  have hb : b ≤ S := bounds.2
  have loss : 2*a+1+d*b < (u+1)^2 := calc
    _ ≤ (d+3)*S+1 := by nlinarith only [ha,Nat.mul_le_mul_left d hb,Nat.zero_le S]
    _ = V*(u+1)+1 := by dsimp [S,V]; rw [pow_succ']; ring
    _ < _ := by dsimp [u]; nlinarith
  have ident : (a+1)^2+d*(a+1)*b=d*b^2+(u+1)^2+d*u := quadratic_invariant d u j
  have rem : b-a+a=b := Nat.sub_add_cancel ab.le
  change d*b*(b-a)<a^2
  nlinarith only [ident,loss,congrArg (fun z : ℕ => d*b*z) rem,Nat.zero_le (d*u)]

end Erdos142SubThreshold
