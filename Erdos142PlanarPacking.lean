import Erdos142PlanarSlab
import Erdos142SlopeSeparation
import Erdos142EnergyConcentration

/-! Euclidean separation and concentration for the three- and four-term planar masks. -/

namespace Erdos142PlanarSlab

open Finset Erdos142Torus Erdos142General Erdos142SlopeSeparation Real MeasureTheory

/-- A narrow-slab packing on the product of one finite alphabet. -/
theorem slab_words {G : Type*} [Fintype G] {d : ℕ} (hd : 0<d) (X : Finset G) (hX : X.Nonempty)
    (f : G→ℝ) {H Δ : ℝ} (hH : 0<H) (hΔ : 0<Δ) (hf : ∀ x∈X, 0≤f x ∧ f x≤H) :
    ∃ a : ℝ, ∃ Y : Finset (Fin d→G),
      (∀ y∈Y, (∀ i, y i∈X) ∧ a ≤ ∑ i, f (y i) ∧ (∑ i, f (y i)) < a+Δ) ∧
      min 1 (Δ/(H*sqrt d))*(X.card:ℝ)^d/8 ≤ Y.card := by
  classical
  letI : Nonempty X := hX.to_subtype
  obtain ⟨a,ha⟩ := Erdos142EnergyConcentration.exists_energy_slab hd (fun _ => ↥X)
    (fun _ x => f x) H Δ hH hΔ (fun _ x => hf x x.property)
  let inc (x : Fin d→X) : Fin d→G := fun i => x i
  have hinj : Function.Injective inc := fun x y h => funext (fun i => Subtype.ext (congrFun h i))
  let E := univ.filter (fun x : Fin d→X => a≤∑ i,f (x i) ∧ (∑ i,f (x i))<a+Δ)
  refine ⟨a,E.image inc,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨fun i => (x i).property,(mem_filter.mp hx).2⟩
  · rw [card_image_of_injective _ hinj]
    simpa [E,Erdos142EnergyConcentration.energy,Fintype.card_fun] using ha

/-- Orbit differences in the prime grid control the squared planar distance.
The two coordinates of a block may have different slopes. -/
theorem orbit_distance {P d : ℕ} [NeZero P] (b : ℕ) (off : Point) (u : Fin (d+d)→ZMod P)
    (hsep : ∀ h : ℕ, 0<h → h≤N →
      ((d+d:ℕ):ℝ)/(4096*(b:ℝ)^2) ≤ (∑ i, (centered ((h:ZMod P)*u i):ℝ)^2)/(P:ℝ)^2)
    (c : Fin d→ZMod P × ZMod P) {h : ℕ} (hh : 0<h) (hle : h≤N) (j : ℕ) :
    let e (i : Fin d) := (u (i.castAdd d),u (i.natAdd d))
    let p (x : ℕ) (i : Fin d) := position off (c i+x • e i)
    ((d+d:ℕ):ℝ)/(4096*(b:ℝ)^2) ≤ ∑ i, distSq (p (j+h) i) (p j i) := by
  dsimp only
  have side (v w : ZMod P) (t : ℝ) :
      (centered ((h:ZMod P)*v):ℝ)^2/(P:ℝ)^2 ≤
        (embedDigit t (w+(j+h) • v)-embedDigit t (w+j • v))^2 := by
    have e : (w+(j+h) • v)-(w+j • v)=(h:ZMod P)*v := by simp [add_smul,nsmul_eq_mul]
    have hs := centered_le_lift t (w+(j+h) • v) (w+j • v)
    rw [e] at hs
    have h0 : 0≤(centered ((h:ZMod P)*v):ℝ)/(P:ℝ) := by positivity
    have hs' := pow_le_pow_left₀ h0 hs 2
    simpa only [div_pow,sq_abs] using hs'
  have old := hsep h hh hle
  rw [Fin.sum_univ_add,add_div,sum_div,sum_div,← sum_add_distrib] at old
  apply old.trans
  apply sum_le_sum
  intro i _
  apply add_le_add (side (u (i.castAdd d)) (c i).1 off.1) (side (u (i.natAdd d)) (c i).2 off.2)

/-- A positive constant depending on the fixed planar mask, uniform in all
widths, dimensions and interval lengths. -/
theorem finite_packing {k : ℕ} (cert : Certificate k) {ρ : ℝ} (hρ : 0<ρ)
    (harea : ρ≤volume.real cert.mask) :
    ∃ F : ℝ, 0<F ∧ ∀ d b N : ℕ, 0<d → 2≤b → N≤b^(2*d) →
      F*N*ρ^d*min 1 (sqrt d/(b:ℝ)^2) ≤ r k N := by
  classical
  let L := ∑ j, |cert.coeff j|
  let C := 4096*(L+1)*(cert.H+1)
  have l0 : 0≤L := sum_nonneg (fun _ _ => abs_nonneg _)
  have hH := cert.height_pos
  have hC : 1≤C := by dsimp [C]; nlinarith [mul_nonneg l0 hH.le]
  refine ⟨1/(8*C),by positivity,?_⟩
  intro d b N hd hb hfit
  have bp : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have dp : 0<(d:ℝ) := by exact_mod_cast hd
  have hk := cert.length_gt_two
  obtain ⟨P,hP,_,u,hsep⟩ := exists_separated (show 0<d+d by omega) hb
    (show N≤b^(d+d) by simpa [two_mul] using hfit)
  letI : NeZero P := ⟨hP.ne_zero⟩
  have ppos : 0<(P:ℝ) := by exact_mod_cast hP.pos
  obtain ⟨off,X,hX,hgrid⟩ := grid_alphabet (P:=P) cert.measurable cert.unit
  have grid : ρ*(P:ℝ)^2 ≤ X.card :=
    (mul_le_mul_of_nonneg_right harea (sq_nonneg _)).trans hgrid
  have hne : X.Nonempty := card_pos.mp (by
    exact_mod_cast (lt_of_lt_of_le (mul_pos hρ (sq_pos_of_pos ppos)) grid))
  let Δ := (d:ℝ)/(4096*(L+1)*(b:ℝ)^2)
  have hΔ : 0<Δ := by dsimp [Δ]; positivity
  obtain ⟨a,Y,hy,hnum⟩ := slab_words hd X hne (fun v => cert.energy (position off v))
    cert.height_pos hΔ (fun v hv => cert.bounds _ (hX v hv))
  let e (i : Fin d) : ZMod P × ZMod P := (u (i.castAdd d),u (i.natAdd d))
  let φ (x : ℕ) (i : Fin d) := x • e i
  obtain ⟨c,A,hA,hin,hcount⟩ := translate_interval φ Y N
  let p (x : ℕ) (i : Fin d) := position off (c i+φ x i)
  have free : APFree k A := by
    intro x v hv
    by_contra hv0
    let z (j : Fin k) := x+j.val*v
    have hmem (j : Fin k) := hy _ (hin _ (hv j.val j.isLt))
    have valid (i : Fin d) (j : Fin k) : p (z j) i∈cert.mask := hX _ ((hmem j).1 i)
    let total (j : Fin k) := ∑ i,cert.energy (p (z j) i)
    have narrow (j : Fin k) : a≤total j ∧ total j<a+Δ := (hmem j).2
    have mid (i : Fin d) (j : ℕ) (hj : j+2<k) :
        Mid (p (x+j*v) i) (p (x+(j+1)*v) i) (p (x+(j+2)*v) i) := by
      apply position_mid
      change (c i+(x+j*v) • e i)+(c i+(x+(j+2)*v) • e i)=
        (c i+(x+(j+1)*v) • e i)+(c i+(x+(j+1)*v) • e i)
      rw [add_add_add_comm,← add_smul,add_add_add_comm (c i),← add_smul]
      congr 2 <;> ring
    have local_gap (i : Fin d) := cert.gap (fun j => p (z j) i) (valid i) (mid i)
    have gap := sum_le_sum (s:=(univ : Finset (Fin d))) (fun i _ => local_gap i)
    have cancel : (∑ i, ∑ j, cert.coeff j * cert.energy (p (z j) i)) =
        ∑ j, cert.coeff j*total j := by
      rw [sum_comm]
      simp only [total,mul_sum]
    rw [cancel] at gap
    have upper := signed_slab cert.coeff total a Δ cert.sum_zero narrow
    have hlen : 2*v≤N := by
      have hh := mem_range.mp (hA (hv 2 hk))
      omega
    have far := orbit_distance b off u hsep c (h:=2*v) (by omega) hlen x
    have low : ((d+d:ℕ):ℝ)/(4096*(b:ℝ)^2) ≤ L*Δ := by
      have he : ∑ i, distSq (p (x+2*v) i) (p x i)=∑ i, distSq (p x i) (p (x+2*v) i) := by
        unfold distSq
        apply sum_congr rfl
        intro i _
        ring
      apply (show ((d+d:ℕ):ℝ)/(4096*(b:ℝ)^2)≤∑ i,distSq (p (x+2*v) i) (p x i) from far).trans
      rw [he]
      simpa only [z,zero_mul,add_zero] using gap.trans upper
    dsimp [Δ] at low
    push_cast at low
    field_simp at low
    nlinarith [mul_nonneg dp.le l0]
  have hr := le_r hA free
  have hrt : (N:ℝ)*Y.card ≤ ((P:ℝ)^2)^d*(r k N) := by
    have ht : N*Y.card ≤ (P*P)^d*A.card := by
      simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,ZMod.card] using hcount
    have h := ht.trans (Nat.mul_le_mul_left _ hr)
    simpa only [pow_two] using (show (N:ℝ)*Y.card≤((P:ℝ)*P)^d*r k N by exact_mod_cast h)
  have scale : min 1 (sqrt d/(b:ℝ)^2)≤C*min 1 (Δ/(cert.H*sqrt d)) := by
    rw [mul_min_of_nonneg _ _ (zero_le_one.trans hC)]
    apply le_min ((min_le_left ..).trans (by simpa using hC))
    apply (min_le_right ..).trans
    dsimp [C,Δ]
    have hs : 0<sqrt d := sqrt_pos.mpr dp
    field_simp
    nlinarith [sq_sqrt dp.le,mul_nonneg l0 hH.le]
  have hY : min 1 (sqrt d/(b:ℝ)^2)*(ρ*(P:ℝ)^2)^d ≤ 8*C*Y.card := calc
    _ ≤ (C*min 1 (Δ/(cert.H*sqrt d)))*(X.card:ℝ)^d := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hnum (by positivity : 0≤8*C)]
  apply le_of_mul_le_mul_left (a:=((P:ℝ)^2)^d) _ (by positivity)
  calc
    _ = (1/(8*C)*N)*(min 1 (sqrt d/(b:ℝ)^2)*(ρ*(P:ℝ)^2)^d) := by rw [mul_pow]; ring
    _ ≤ (1/(8*C)*N)*(8*C*Y.card) := by gcongr
    _ = N*Y.card := by field_simp
    _ ≤ _ := hrt

end Erdos142PlanarSlab
