import Erdos142PolynomialSlab
import Erdos142PlanarPacking
import Erdos142FlexibleRadix

/-! Terminal packing for ordinary polynomial trajectories of arbitrary fixed degree. -/

noncomputable section
namespace Erdos142PolynomialTerminal
open Finset Polynomial Real Erdos142FlexibleRadix Erdos142PlanarSlab
  Erdos142PolynomialSlab Erdos142SlopeSeparation

private def alphabet (P B : ℕ) [NeZero P] : Finset (ZMod P) :=
  univ.filter (fun v => B*v.val<P)

private theorem alphabet_size (P B : ℕ) [NeZero P] (hB : 0<B) :
    P ≤ B*(alphabet P B).card := by
  classical
  let t := (P-1)/B+1
  have hp := NeZero.pos P
  have ht : t≤P := by dsimp [t]; have := Nat.div_le_self (P-1) B; omega
  let f (i : Fin t) : ZMod P := i.val
  have hf (i) : (f i).val=i.val := by
    simp only [f,ZMod.val_natCast,Nat.mod_eq_of_lt (i.isLt.trans_le ht)]
  have inside (i) : f i∈alphabet P B := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [hf]
    have hi : i.val≤(P-1)/B := by have := i.isLt; dsimp [t] at this; omega
    have hh := (Nat.le_div_iff_mul_le hB).mp hi
    rw [Nat.mul_comm] at hh
    omega
  have inj : Function.Injective f := fun i j he =>
    Fin.ext (by rw [←hf i,←hf j,he])
  have count : t≤(alphabet P B).card := by
    simpa using card_le_card_of_injOn f (s:=univ) (fun i _ => inside i) inj.injOn
  have hdiv := Nat.div_add_mod (P-1) B
  have hmod := Nat.mod_lt (P-1) hB
  calc
    P ≤ B*t := by dsimp [t]; rw [Nat.mul_add]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ count

private def read {P : ℕ} (v : ZMod P) : ℝ := (v.val:ℝ)/P

private theorem congr_read {P : ℕ} [NeZero P] (c u : ZMod P) (z : ℕ) :
    ∃ a : ℤ, read (c+(z:ZMod P)*u)=read c+read u*z+a := by
  let x := c.val+z*u.val
  have hx : (x:ZMod P)=c+(z:ZMod P)*u := by simp [x]
  refine ⟨-((x/P:ℕ):ℤ),?_⟩
  rw [←hx]
  unfold read
  rw [ZMod.val_natCast]
  have e : (x%P:ℕ)+(P:ℝ)*(x/P:ℕ)=c.val+(z:ℝ)*u.val := by
    exact_mod_cast Nat.mod_add_div x P
  simp only [Int.cast_neg,Int.cast_natCast]
  field_simp [show (P:ℝ)≠0 by exact_mod_cast NeZero.ne P]
  linear_combination e

/-- Data supplied by finite torus averaging, independently of which
polynomial trajectories the mask can rectify. -/
structure SlabData (n b N B K : ℕ) (U : ℝ) where
  A : Finset ℕ
  sub : A⊆range N
  freq : Fin n→ℝ
  off : Fin n→ℝ
  x : ℕ→Fin n→ℝ
  R : ℝ
  Δ : ℝ
  lo : ℝ
  width_pos : 0<Δ
  small : U*Δ < min 1 R
  mask : ∀ z∈A, ∀ i, 0≤x z i ∧ x z i<1/(B:ℝ)
  congruent : ∀ z i, ∃ a:ℤ, x z i=off i+freq i*z+a
  slab : ∀ z∈A, lo≤∑ i,(x z i)^2 ∧ (∑ i,(x z i)^2)≤lo+Δ
  separated : ∀ h:ℤ,h≠0 → |h|≤((K*N:ℕ):ℤ) → ∀ a:Fin n→ℤ,
    R≤∑ i,(freq i*h+a i)^2
  count : (1/(8*(8192*U*(K:ℝ)^2)))*(N:ℝ)*min 1 (sqrt n/(b:ℝ)^2)
    ≤ (B:ℝ)^n*A.card

/-- Finite shell data with independent alphabet and scalar step factors. -/
theorem exists_slab_data {n b N B K : ℕ} {U : ℝ} (hB : 0<B) (hK : 0<K) (hU : 1≤U)
    (hn : 0<n) (hb : 2≤b) (hnb : n^2≤b) (hN : N≤b^n) :
    Nonempty (SlabData n b N B K U) := by
  classical
  have hb' : 2≤K*b := (Nat.le_mul_of_pos_left _ hK).trans' hb
  have powbound : K*N≤(K*b)^n := by
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul (Nat.le_self_pow hn.ne' K) hN
  obtain ⟨P,hprime,hNP,u,hsep⟩ := exists_separated hn hb' powbound
  let _ : Fact P.Prime := ⟨hprime⟩
  let X := alphabet P B
  have hXsize := alphabet_size P B hB
  have hX : X.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,by simp [hprime.pos]⟩⟩
  let R := (n:ℝ)/(4096*((K*b:ℕ):ℝ)^2)
  let T := 8192*U*(K:ℝ)^2
  let Δ := (n:ℝ)/(T*(b:ℝ)^2)
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hbR : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have hBR : (0:ℝ)<B := by exact_mod_cast hB
  have hKR : (0:ℝ)<K := by exact_mod_cast hK
  have hUR : 0<U := by linarith
  have hpR : (0:ℝ)<P := by exact_mod_cast hprime.pos
  have ht : 0<T := by dsimp [T]; positivity
  have hΔ : 0<Δ := by dsimp [Δ]; positivity
  obtain ⟨lo,Y,hY,hcount⟩ := slab_words hn X hX (fun w => (read w)^2) (H:=1) (by norm_num)
    hΔ (fun x _ => ⟨sq_nonneg _,by
      have hh : read x≤1 := (div_le_one (by exact_mod_cast hprime.pos : (0:ℝ)<P)).mpr
        (by exact_mod_cast x.val_lt.le)
      have h0 : 0≤read x := by unfold read; positivity
      nlinarith⟩)
  let φ (z : ℕ) (i : Fin n) := (z:ZMod P)*u i
  obtain ⟨c,A,ha,hy,hcard⟩ := translate_interval φ Y N
  let x (z : ℕ) (i : Fin n) := read (c i+φ z i)
  have hit (z) (hz : z∈A) := hY _ (hy _ hz)
  refine ⟨⟨A,ha,(fun i => read (u i)),(fun i => read (c i)),x,R,Δ,lo,hΔ,?_,?_,
    (fun z i => congr_read ..),(fun z hz => ⟨(hit z hz).2.1,(hit z hz).2.2.le⟩),
    signed_lifts u R hsep,?_⟩⟩
  · have tR : U*Δ=R/2 := by
      dsimp [Δ,R,T]; push_cast; field_simp; ring
    have Rpos : 0<R := by dsimp [R]; positivity
    have square : (n:ℝ)≤b := by
      exact_mod_cast (show n≤b by nlinarith)
    have cap : R≤1 := by
      unfold R
      apply (div_le_one (by positivity)).mpr
      push_cast
      have K1 : (1:ℝ)≤K := by exact_mod_cast hK
      have b1 : (1:ℝ)≤b := by exact_mod_cast (show 1≤b by omega)
      have bg : (b:ℝ)≤K*b := le_mul_of_one_le_left hbR.le K1
      nlinarith [mul_self_le_mul_self hbR.le bg,sq_nonneg ((b:ℝ)-1)]
    rw [tR]; exact lt_min (by linarith) (by linarith)
  · intro z hz i
    have h : B*(c i+φ z i).val<P := (mem_filter.mp ((hit z hz).1 i)).2
    change 0≤((c i+φ z i).val:ℝ)/P ∧ ((c i+φ z i).val:ℝ)/P<1/(B:ℝ)
    refine ⟨by positivity,(div_lt_div_iff₀ hpR hBR).mpr ?_⟩
    rw [one_mul,mul_comm]
    exact_mod_cast h
  · have size : (N:ℝ)*Y.card≤(P:ℝ)^n*A.card := by
      simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_mul,Nat.cast_pow]
        using (show ((N*Y.card:ℕ):ℝ)≤((Fintype.card (Fin n→ZMod P)*A.card:ℕ):ℝ) by exact_mod_cast hcard)
    have each : (P:ℝ) ≤ B*(X.card:ℝ) := by exact_mod_cast hXsize
    have pow := pow_le_pow_left₀ (Nat.cast_nonneg P : (0:ℝ)≤P) each n
    rw [mul_pow] at pow
    have ht1 : 1≤T := by
      dsimp [T]
      have h1 : (1:ℝ)≤K := by exact_mod_cast hK
      nlinarith [one_le_mul_of_one_le_of_one_le hU (show (1:ℝ)≤(K:ℝ)^2 from one_le_pow₀ h1)]
    have sr := Real.sq_sqrt (Nat.cast_nonneg n)
    have srpos := Real.sqrt_pos.mpr hn'
    have rel : Δ/(1*sqrt n)=(1/T)*(sqrt n/(b:ℝ)^2) := by
      dsimp [Δ]; field_simp; nlinarith
    have cut : (1/T)*min 1 (sqrt n/(b:ℝ)^2) ≤ min 1 (Δ/(1*sqrt n)) := by
      rw [rel]
      apply le_min
      · exact (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)).trans
          (by rw [mul_one]; exact (div_le_one ht).mpr ht1)
      · exact mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)
    let g := min 1 (sqrt n/(b:ℝ)^2)
    have hg : 0≤g := le_min (by norm_num) (by positivity)
    have hXY : (X.card:ℝ)^n*g ≤ 8*T*Y.card := by
      let v := min 1 (Δ/(1*sqrt n))
      have h1 : g≤v*T := (div_le_iff₀ ht).mp (by simpa [g,v,div_eq_mul_inv,mul_comm] using cut)
      have h2 : v*(X.card:ℝ)^n≤(Y.card:ℝ)*8 := (div_le_iff₀ (by norm_num)).mp hcount
      calc
        _ ≤ (X.card:ℝ)^n*(v*T) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = T*(v*(X.card:ℝ)^n) := by ring
        _ ≤ T*((Y.card:ℝ)*8) := mul_le_mul_of_nonneg_left h2 ht.le
        _ = _ := by ring
    have div : (P:ℝ)^n*(g*N) ≤ (P:ℝ)^n*(8*T*(B:ℝ)^n*A.card) := calc
      _ ≤ ((B:ℝ)^n*(X.card:ℝ)^n)*(g*N) := by gcongr
      _ = (B:ℝ)^n*N*((X.card:ℝ)^n*g) := by ring
      _ ≤ (B:ℝ)^n*N*(8*T*Y.card) := by gcongr
      _ = (8*T*(B:ℝ)^n)*(N*Y.card) := by ring
      _ ≤ (8*T*(B:ℝ)^n)*(P^n*A.card) := by gcongr
      _ = _ := by ring
    have e := le_of_mul_le_mul_left div (by positivity : 0<(P:ℝ)^n)
    change 1/(8*T)*(N:ℝ)*g≤(B:ℝ)^n*A.card
    field_simp
    linarith

/-- Terminal slab count for ordinary degree-D trajectories. -/
theorem ordinary {D k : ℕ} (hD : 0<D) (hk : 2*D<k) :
    ∃ F : ℝ, 0<F ∧ ∀ᶠ b : ℕ in Filter.atTop, ∀ n N : ℕ,
      0<n → n^2≤b → 0<N → N≤b^n → ∃ A : Finset ℕ,
        A⊆range N ∧ Admits k D 0 A ∧
          F*N*min 1 (sqrt n/(b:ℝ)^2) ≤ ((2^D:ℕ):ℝ)^n*A.card := by
  refine ⟨1/(8*(8192*(4:ℝ)^D*((2:ℝ)^D)^2)),by positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with b hb n N hn hnb _ hN
  obtain ⟨v⟩ := exists_slab_data (N:=N) (B:=2^D) (K:=2^D) (U:=(4:ℝ)^D)
    (by positivity) (by positivity) (one_le_pow₀ (by norm_num)) hn hb hnb hN
  refine ⟨v.A,v.sub,?_,by simpa only [Nat.cast_pow,Nat.cast_ofNat] using v.count⟩
  intro z fit hz
  obtain ⟨p,a,hp,haz,hfit⟩ := fit
  have az : a=0 := by simpa using haz
  have hpz (j) (hj : j<k) : (z j:ℝ)=p.eval (j:ℝ) := by simpa [az] using hfit j hj
  have coordinate (i) : ∃ q : ℝ[X], q.natDegree≤D ∧ ∀ j<k, v.x (z j) i=q.eval (j:ℝ) := by
    let f := C (v.off i)+C (v.freq i)*p
    have hf : f.natDegree≤D := (natDegree_add_le _ _).trans
      (max_le (by rw [natDegree_C]; omega) ((natDegree_C_mul_le _ _).trans hp))
    apply rectify (by omega) f hf (fun j => v.x (z j) i)
      (fun j hj => by simpa only [Nat.cast_pow,Nat.cast_ofNat] using v.mask _ (hz j hj) i)
    intro j hj
    obtain ⟨w,hw⟩ := v.congruent (z j) i
    exact ⟨w,by simpa [f,hpz j hj] using hw⟩
  choose q hq eq using coordinate
  apply rigid hk z (fun j hj => (mem_range.mp (v.sub (hz j hj))).le) q hq v.freq v.off
    v.R v.Δ v.lo v.width_pos.le v.small _ _ v.separated
  · intro j hj i
    rw [←eq i j hj]
    exact v.congruent _ _
  · intro j hj
    simp only [←eq _ j hj]
    exact v.slab _ (hz j hj)

end Erdos142PolynomialTerminal
