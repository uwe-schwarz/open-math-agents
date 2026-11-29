import Erdos142PairEnergy
import Erdos142EnergyPeriods
import Erdos142EnergyPump

/-! Local almost-periodicity at a fixed scale after controlling both self-correlations. -/

noncomputable section
namespace Erdos142FlatPeriods
open Finset ZMod Erdos142Bohr Erdos142BohrGeometry Erdos142BohrStep Erdos142BohrSpectral
open Erdos142AlmostPeriods Erdos142AlmostFourier Erdos142EnergySwitch Erdos142LocalChang
open Erdos142KMPeriods Erdos142EnergyPeriods Erdos142EnergyPump Erdos142SiftIncrement
open scoped Pointwise
variable {P : ℕ} [NeZero P]

/-- Only the shifts reachable from the origin in n steps enter this estimate. -/
theorem walk_close_local {Γ X : Finset (ZMod P)} {b : ZMod P} (hb : b∈X) {s R : ℝ}
    (hs : X⊆bohr Γ s) (f : ZMod P → ℝ) {e : ℝ}
    (h : ∀u∈X,∀v∈X,∀t∈bohr Γ R, |f (t+u-v)-f t|≤e)
    (n : ℕ) {q : ℝ} {t : ZMod P} (ht : t∈bohr Γ q) (hsize : q+2*n*s≤R) (sp : 0≤ s) :
    |walk X b f n t-f t|≤n*e := by
  have pos : 0<(X.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨b,hb⟩
  induction n generalizing t q with
  | zero => simp [walk]
  | succ n ih =>
    have hsub : walk X b f (n+1) t-f t =
        (∑ x∈X,(walk X b f n (t+b-x)-f t))/X.card := by
      simp [walk,average,sum_sub_distrib,nsmul_eq_mul,sub_div,pos.ne']
    rw [hsub,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _x∈X, ((n:ℝ)*e+e) := by
        apply sum_le_sum
        intro x hx
        have next := ih (sub_mem (add_mem ht (hs hb)) (hs hx))
          (by push_cast at hsize; linarith only [hsize])
        have tR := bohr_mono Γ (show q≤R by
          linarith [show 0≤2*((n+1:ℕ):ℝ)*s by positivity]) ht
        exact (abs_sub_le _ (f (t+b-x)) _).trans (add_le_add next (h b hb x hx t tR))
      _ = _ := by simp [nsmul_eq_mul]; ring

private theorem rank_fixed {j h : ℕ} (hj : j≤10^5*(h+1)^2) :
    budget j 1 ≤ 10^26*(h+1)^4 := by
  have hH : 1≤(h+1)^2 := Nat.one_le_pow _ _ (by omega)
  have jx : j+3≤200000*(h+1)^2 := by change j≤100000*(h+1)^2 at hj; omega
  have a : (j+1)*words j 1 ≤ (2^32*441)*(j+3)^2 := by
    unfold words
    calc
      _ ≤ (j+3)*((2^32*(1+20)^2)*(j+3)) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have r : budget j 1 ≤ 10^15*(j+3)^2 := by
    unfold budget
    have : 0<(j+3)^2 := by positivity
    omega
  apply r.trans
  calc
    _ ≤ 10^15*(200000*(h+1)^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left jx 2)
    _ = (10^15*200000^2)*(h+1)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

/-- The two sets being sifted may occupy translates of the very same regular Bohr set.
A bounded self-correlation permits a constant walk length in the smaller sampling window. -/
theorem gain (A Γ Y Z L : Finset (ZMod P)) {R : ℝ} (u v : ZMod P) (j h : ℕ)
    (hR : 0<R) (hR1 : R≤1) (reg : Regular Γ R (1/10000))
    (hj : j≤10^5*(h+1)^2) (hA : A.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (subY : Y ⊆ (bohr Γ R).image (fun z => z+u)) (subZ : Z ⊆ (bohr Γ R).image (fun z => z+v))
    (densY : (1/2:ℝ)^j*(bohr Γ R).card≤Y.card) (densZ : (1/2:ℝ)^j*(bohr Γ R).card≤Z.card)
    {T : ℝ} (hT : 0<T) (high : ∀d∈L,T≤(Erdos142Sifting.diffCount A d:ℝ))
    (hit : 1-1/128≤fraction Y Z L 0)
    (selfY : pairMean A Y Y≤8*T) (selfZ : pairMean A Z Z≤8*T) :
    ∃ (Λ : Finset (ZMod P)) (b : ℝ) (y : ZMod P), Λ.card≤Γ.card+10^40*(h+1)^4 ∧
      R/(10^50*((Γ.card:ℝ)+1)^2*((h:ℝ)+1)^4) ≤ b ∧ b≤1 ∧ Regular Λ b (1/10000) ∧
      (1-1/64)*T/A.card ≤ avg A (bohr Λ b) y := by
  classical
  let d := (Γ.card:ℝ)+1
  let ε := (1/10000:ℝ)
  let e := ε/(32*d)
  let ν := (1/10000:ℝ)
  let R₀ := R/(10^8*d)
  let U := bohr Γ ((1+e)*R)
  let W := U.image (fun w => w+u)
  have dp : 0<d := by dsimp [d]; positivity
  have d1 : 1≤d := by dsimp [d]; linarith [show 0≤(Γ.card:ℝ) by positivity]
  have ep : 0<ε := by norm_num [ε]
  have e1 : ε≤1 := by norm_num [ε]
  have vp : 0<ν := by norm_num [ν]
  have v1 : ν≤1 := by norm_num [ν]
  have p0 : 0<R₀ := div_pos hR (by positivity)
  have small : R₀≤R := by
    apply div_le_self hR.le
    linarith [d1]
  obtain ⟨s,slow,shi,regs⟩ := exists_regular Γ p0 ep e1
  have sp : 0<s := lt_of_lt_of_le (half_pos p0) slow
  have short : 34*s≤e*R := by
    calc
      _ ≤ 34*R₀ := by gcongr
      _ ≤ _ := by dsimp [R₀,e,ε]; field_simp; nlinarith [mul_pos hR dp]
  have cap : (U.card:ℝ) ≤ 2*(bohr Γ R).card := by
    have lim := outer hR.le ep.le reg
    have split := card_le_card_sdiff_add_card (s:=U) (t:=bohr Γ R)
    have key : (U.card:ℝ)≤((U\bohr Γ R).card:ℝ)+(bohr Γ R).card := by exact_mod_cast split
    change ((U\bohr Γ R).card:ℝ)≤ε*(bohr Γ R).card at lim
    linarith only [lim,key,mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg (α:=ℝ) (bohr Γ R).card)]
  let S := bohr Γ s
  let M := -Y
  have hM : M.Nonempty := by simpa [M] using hY
  have hS : S.Nonempty := ⟨0,zero_mem _ sp.le⟩
  have volume {V : Finset (ZMod P)} (hv : (1/2:ℝ)^j*(bohr Γ R).card≤V.card) :
      U.card≤2^(j+1)*V.card := by
    rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity : 0<(2:ℝ)^j)] at hv
    have h' : (U.card:ℝ)≤(2:ℝ)^(j+1)*V.card := by rw [pow_succ]; linarith only [cap,hv]
    exact_mod_cast h'
  have vol : (W.card:ℝ) ≤ (2:ℝ)^(j+1)*M.card := by
    dsimp [W,M]
    rw [card_image_of_injective _ (add_left_injective _),card_neg]
    exact_mod_cast volume densY
  have sumvol : (Z+S).card≤2^(j+1)*Z.card := by
    have sub : Z+S⊆U.image (fun w => w+v) := by
      intro y hy
      obtain ⟨z,hz,t,ht,rfl⟩ := mem_add.mp hy
      obtain ⟨z',hz',rfl⟩ := mem_image.mp (subZ hz)
      apply mem_image.mpr
      refine ⟨z'+t,bohr_mono Γ (show R+s≤(1+e)*R by linarith only [short,sp]) (add_mem hz' ht),by abel⟩
    exact (card_le_card sub).trans ((card_image_of_injective _ (add_left_injective _)).le.trans (volume densZ))
  let δ := 1/(4096*((1:ℝ)+20))
  let n := words j 1
  have hn : j+3≤n := Nat.le_mul_of_pos_left _ (by decide)
  obtain ⟨X,xS,sizes,period⟩ := local_periods (p:=j+3) (by omega) hn Z M L S W hZ hM hS δ
    (by norm_num [δ]) (sample_ok j 1 (by positivity) vol)
  let l := (j+1)*n+1
  let ξ := (1/2:ℝ)^l
  have dense : ξ*S.card≤(X.card:ℝ) := cluster_density sizes hZ.card_pos sumvol
  have xp : 0<ξ := by dsimp [ξ]; positivity
  have ne : X.Nonempty := card_pos.mp (by
    exact_mod_cast (mul_pos xp (by exact_mod_cast hS.card_pos : 0<(S.card:ℝ))).trans_le dense)
  obtain ⟨x,hx⟩ := ne
  have sz : rankBudget ξ ≤ 10^26*(h+1)^4 := (rank_budget_power l).trans (rank_fixed hj)
  obtain ⟨Λ,b,rnk,lo,hi,rb,phase⟩ := refine_regular Γ X sp ((shi.trans small).trans hR1)
    ep e1 xp vp v1 regs xS dense sz
  have lo' : s*ε*ν/(400000*d*(10^26*((h:ℝ)+1)^4))≤b := by
    push_cast at lo
    convert lo using 1 <;> norm_num [d]
  have bp : 0<b := lt_of_lt_of_le (by positivity) lo'
  have test {t : ZMod P} {q : ℝ} (ht : t∈bohr Γ q) (hsmall : q≤34*s) :
      ∀m∈M,t-m∈W := by
    intro m hm
    change m∈ -Y at hm
    obtain ⟨w,hw,hwe⟩ : ∃w∈Y,-w=m := Finset.mem_neg.mp hm
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (subY hw)
    rw [←hwe]
    apply mem_image.mpr
    refine ⟨y+t,bohr_mono Γ (show R+q≤(1+e)*R by linarith only [short,hsmall]) (add_mem hy ht),?_⟩
    abel
  let f := average M (avg L Z)
  have close : |walk X x f 16 0-f 0|≤16*(2*δ) := by
    apply walk_close_local hx xS _ (R:=32*s) (q:=0) _ 16 (zero_mem _ le_rfl) (by norm_num) sp.le
    intro y hy z hz t ht
    have t' := sub_mem (add_mem ht (xS hy)) (xS hz)
    exact period y hy z hz t (test ht (by linarith only [sp])) (test t' (by ring_nf; rfl))
  have selfM : Erdos142PairEnergy.self A M≤8*T := by
    rw [show M= -Y by rfl,Erdos142PairEnergy.self_neg]; exact selfY
  have mass := Erdos142PairEnergy.mass_of_self A M Z selfM selfZ
  have base : 1-1/128≤f 0 := by rwa [fraction_average] at hit
  obtain ⟨y,gy⟩ := switched_at_zero A M Z L X (bohr Λ b) hA hM hZ x hx ⟨0,zero_mem Λ bp.le⟩
    hT.le vp.le 16 high base close (fun z hz k hk => phase k hk (-z) (neg_mem.mpr hz)) (8*T) mass
  refine ⟨Λ,b,y,rnk.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _),?_,hi,rb,?_⟩
  · apply le_trans _ lo'
    change R/(10^50*d^2*((h:ℝ)+1)^4) ≤ s*ε*ν/(400000*d*(10^26*((h:ℝ)+1)^4))
    have half : R/(2*(10^8*d))≤ s := by simpa only [R₀,div_div,mul_comm (10^8*d) 2] using slow
    dsimp [ε,ν]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have q := (div_le_iff₀ (by positivity : 0<(2:ℝ)*(10^8*d))).mp half
    nlinarith only [mul_le_mul_of_nonneg_right q (show 0≤d*((h:ℝ)+1)^4 by positivity),
      show 0≤ s*d^2*((h:ℝ)+1)^4 by positivity]
  · apply le_trans _ gy
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    dsimp [δ,ν]; norm_num; linarith only [hT]

end Erdos142FlatPeriods
