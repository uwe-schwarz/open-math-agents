import Erdos142DensityCells
import Erdos142MidpointHoles
import Erdos142PotentialBarrier

/-! Height required by a three-term progression potential on a dense set of integers. -/

open Finset Erdos142MidpointHoles Erdos142DensityCells Erdos142PotentialBarrier

namespace Erdos142DenseMidpoint

/-- More permitted radii than missing sites guarantee a legal midpoint move. -/
theorem exists_minStep {S : Finset ℤ} {lo hi y : ℤ} {R : ℕ}
    (hleft : lo ≤ y-R) (hright : y+R ≤ hi) (hholes : (Icc lo hi \ S).card < R) :
    ∃ h ≤ R, IsMinStep S y h := by
  classical
  let H := Icc lo hi \ S
  have ex : ∃ h : ℕ, 0<h ∧ h≤R ∧ y-h∈S ∧ y+h∈S := by
    by_contra! none
    have sub : Icc 1 R ⊆ H.image (fun z => (z-y).natAbs) := by
      intro j hj
      obtain ⟨hj₀,hjR⟩ := mem_Icc.mp hj
      by_cases ha : y-j∈S
      · have hb := none j hj₀ hjR ha
        refine mem_image.mpr ⟨y+j,mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hb⟩,?_⟩
        simp
      · refine mem_image.mpr ⟨y-j,mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,ha⟩,?_⟩
        simp
    have hc := (card_le_card sub).trans card_image_le
    simp only [Nat.card_Icc, Nat.add_one_sub_one] at hc
    exact (Nat.not_le_of_lt hholes) hc
  let h := Nat.find ex
  obtain ⟨hp,hr,ha,hb⟩ := Nat.find_spec ex
  refine ⟨h,hr,hp,ha,hb,?_⟩
  rintro j hj hjh ⟨hja,hjb⟩
  exact (Nat.find_min ex hjh) ⟨hj,by omega,hja,hjb⟩

/-- A bounded perturbation of a convex barrier cannot attain its maximum at a site
where the second difference is positive on an available move. -/
theorem barrier_oscillation {T : Finset ℤ} {F G : ℤ → ℝ} {start : ℤ}
    (hs : start ∈ T) {H K low high : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x ∈ T, 0 ≤ F x ∧ F x ≤ H) (hstart : G start ≤ low)
    (hstep : ∀ x ∈ T, G x < high → ∃ h : ℕ, x-h ∈ T ∧ x+h ∈ T ∧
      1 ≤ secondDiff F x h ∧ secondDiff G x h ≤ K) :
    high-low ≤ (K+1)*H := by
  classical
  let score (x : ℤ) := (K+1)*F x-G x
  obtain ⟨x,hx,hm⟩ := T.exists_max_image score ⟨start,hs⟩
  have kg : 0 ≤ K+1 := by linarith
  have hg : high ≤ G x := by
    by_contra! h
    obtain ⟨s,ha,hb,hf,hg⟩ := hstep x hx h
    have hl := hm _ ha
    have hr := hm _ hb
    dsimp [score] at hl hr
    unfold secondDiff at hf hg
    nlinarith only [hl,hr,hg,mul_le_mul_of_nonneg_left hf kg]
  have hmax := hm _ hs
  dsimp [score] at hmax
  linarith only [hmax,hg,hstart,mul_nonneg kg (hF start hs).1,
    mul_le_mul_of_nonneg_left (hF x hx).2 kg]

/-- Casting a natural interval to the integers preserves every cell count. -/
private theorem cast_mass (S : Finset ℕ) (a v : ℕ) :
    (S.image ((↑) : ℕ → ℤ) ∩ Ico (a:ℤ) (a+v)).card = mass S a v := by
  have eq : S.image ((↑) : ℕ → ℤ) ∩ Ico (a:ℤ) (a+v) =
      (S ∩ Ico a (a+v)).image ((↑) : ℕ → ℤ) := by
    ext z
    constructor
    · intro h
      obtain ⟨hs,hi⟩ := mem_inter.mp h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨z,mem_inter.mpr ⟨hz,mem_Ico.mpr (by exact_mod_cast mem_Ico.mp hi)⟩,rfl⟩
    · intro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      obtain ⟨hs,hi⟩ := mem_inter.mp hz
      exact mem_inter.mpr ⟨mem_image.mpr ⟨z,hs,rfl⟩,mem_Ico.mpr (by exact_mod_cast mem_Ico.mp hi)⟩
  rw [eq, card_image_of_injective]
  · rfl
  · exact CharZero.cast_injective

/-- Bounds on the missing sites in a subcell follow from its occupied sites. -/
private theorem holes_card {T I cell : Finset ℤ} (hcell : cell ⊆ I) :
    ((I \ T) ∩ cell).card + (T ∩ cell).card = cell.card := by
  have heq : (I \ T) ∩ cell = cell \ (T ∩ cell) := by
    ext z
    simp only [mem_inter, mem_sdiff]
    constructor
    · rintro ⟨⟨_,ht⟩,hc⟩
      exact ⟨hc,fun h => ht h.1⟩
    · rintro ⟨hc,ht⟩
      exact ⟨⟨hcell hc,fun h => ht ⟨h,hc⟩⟩,hc⟩
  rw [heq,card_sdiff_add_card_eq_card inter_subset_right]

/-- Apply the cellwise barrier on an interval with a populated central cell. -/
theorem local_height {T : Finset ℤ} {u : ℤ} {q k v : ℕ} {β C H : ℝ}
    (hq : 1 ≤ q) (hk : 1 ≤ k) (hv : 0 < v) (hβ : 0 ≤ β) (hC : 2 < C)
    (hcoef : 0 < 1-C*β) (hmargin : 1 < (1-2*β)*(q:ℝ))
    (hklarge : 2 + 4*C*β*q ≤ (1-C*β)*k)
    (hT : T ⊆ Ico u (u+(2*q*k:ℕ)*(v:ℤ)))
    (hwhole : ((Ico u (u+(2*q*k:ℕ)*(v:ℤ)) \ T).card : ℝ) ≤ β*(2*q*k)*v)
    (hcell : ∀ i < 2*q*k, (((Ico u (u+(2*q*k:ℕ)*(v:ℤ)) \ T) ∩
      Ico (u+(i:ℤ)*v) (u+((i+1:ℕ):ℤ)*v)).card : ℝ) ≤ β*v)
    (hstart : ∃ x ∈ T, u+(q*k:ℕ)*(v:ℤ) ≤ x ∧ x < u+(q*k:ℕ)*(v:ℤ)+v)
    (F : ℤ → ℝ) (hF : ∀ x ∈ T, 0 ≤ F x ∧ F x ≤ H)
    (hgap : ∀ x ∈ T, ∀ h, IsMinStep T x h → 1 ≤ secondDiff F x h) :
    (v:ℝ)^2 ≤ (C^2/(4*(C-2))+1)*H := by
  let B := 2*q*k
  let j := q*k
  let c : ℤ := u+(j:ℤ)*v
  let top : ℤ := u+(B:ℤ)*v
  let holes := Ico u top \ T
  have hbox : Icc u (top-1) = Ico u top := by ext; simp
  let D := C^2/(4*(C-2))
  have hD : 0 ≤ D := div_nonneg (sq_nonneg _) (by positivity)
  obtain ⟨a,b,hb⟩ := affine_barrier_bounds (holes := holes) (u := u)
    (B := B) (v := v) (j := j) (by dsimp [B,j]; nlinarith) hβ (by linarith : 0≤C)
    sdiff_subset hcell
  let G (x : ℤ) := (x:ℝ)^2-C*holePotential holes x-(a*x+b)
  have rangeG (x : ℤ) : (1-C*β)*((x:ℝ)-(c:ℝ))^2 - 2*C*β*B*(v:ℝ)^2 ≤ G x ∧
      G x ≤ ((x:ℝ)-(c:ℝ))^2 := hb x
  obtain ⟨z,hz,hzl,hzu⟩ := hstart
  have hv' : (0:ℝ)<v := by exact_mod_cast hv
  have hkr : (1:ℝ)≤k := by exact_mod_cast hk
  have hcenter : G z ≤ (v:ℝ)^2 := by
    apply (rangeG z).2.trans
    have lo : (c:ℝ)≤(z:ℝ) := by exact_mod_cast hzl
    have hi : (z:ℝ)<(c:ℝ)+v := by exact_mod_cast hzu
    nlinarith only [mul_nonneg (show 0≤(v:ℝ)-((z:ℝ)-c) by linarith)
      (show 0≤(v:ℝ)+((z:ℝ)-c) by linarith)]
  have count := barrier_oscillation (T := T) (F := F) (G := G) hz hD hF hcenter
    (high := 2*(v:ℝ)^2) (by
      intro x hx hlow
      have small : |(x:ℝ)-(c:ℝ)| < (k:ℝ)*v := by
        by_contra! far
        have hsq : ((k:ℝ)*v)^2 ≤ ((x:ℝ)-(c:ℝ))^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : (0:ℝ)≤k*v) far 2
        have bound := (rangeG x).1
        have hB : (B:ℝ)=2*(q:ℝ)*k := by dsimp [B]; push_cast; ring
        rw [hB] at bound
        have h₂ := mul_le_mul_of_nonneg_right hklarge (show 0≤(k:ℝ)*(v:ℝ)^2 by positivity)
        have h₃ := mul_le_mul_of_nonneg_left hsq hcoef.le
        nlinarith only [h₂,h₃,bound,hlow,
          mul_nonneg (sub_nonneg.mpr hkr) (sq_nonneg (v:ℝ))]
      obtain ⟨hlo,hhi⟩ := abs_lt.mp small
      have xl : c-(k:ℤ)*v < x := by exact_mod_cast (by linarith : (c:ℝ)-k*v<(x:ℝ))
      have xr : x < c+(k:ℤ)*v := by exact_mod_cast (by linarith : (x:ℝ)<(c:ℝ)+k*v)
      let R := (q-1)*k*v
      have hqreal : (q:ℝ) - 1 = (q-1:ℕ) := by rw [Nat.cast_sub hq]; norm_num
      have Rholes : holes.card < R := by
        have hm := mul_lt_mul_of_pos_right hmargin (mul_pos (lt_of_lt_of_le zero_lt_one hkr) hv')
        have hr : (R:ℝ)=((q:ℝ)-1)*k*v := by dsimp [R]; push_cast; rw [hqreal]
        have : (holes.card:ℝ)<(R:ℝ) := by rw [hr]; nlinarith only [hm,hwhole]
        exact_mod_cast this
      have region : u≤x-(R:ℤ) ∧ x+(R:ℤ)≤top-1 := by
        have hr : (R:ℤ)=((q:ℤ)-1)*k*v := by
          dsimp [R]; simp only [Nat.cast_sub hq,Nat.cast_one]
        have hc : c=u+(q:ℤ)*k*v := by simp [c,j]
        have he : top=u+2*(q:ℤ)*k*v := by simp [top,B]
        rw [hr,he]
        rw [hc] at xl xr
        constructor <;> linarith
      obtain ⟨h,_,hm⟩ := exists_minStep region.1 region.2 (by simpa only [hbox] using Rholes)
      have hloc := hT hm.2.2.1
      have hloc' := hT hm.2.1
      have hu : u≤x-(h:ℤ) := (mem_Ico.mp hloc').1
      have hh : x+(h:ℤ)≤top-1 := by have z := (mem_Ico.mp hloc).2; change x+(h:ℤ)<top at z; omega
      have hadj := minStep_adjusted_upper hm hu hh hC
      rw [hbox] at hadj
      refine ⟨h,hm.2.1,hm.2.2.1,hgap x hx h hm,?_⟩
      unfold secondDiff at hadj ⊢
      dsimp only [G]
      push_cast
      dsimp only at hadj
      push_cast at hadj
      dsimp only [D,holes]
      linarith only [hadj])
  linarith

/-- Convert occupied natural-number cells to the hole bounds of the local theorem. -/
private theorem nat_height {S : Finset ℕ} {u q k v : ℕ} {β C H : ℝ}
    (hq : 1≤q) (hk : 1≤k) (hv : 0<v) (hβ : 0≤β) (hβ' : β<1) (hC : 2<C)
    (hcoef : 0<1-C*β) (hmargin : 1<(1-2*β)*(q:ℝ)) (hklarge : 2+4*C*β*q ≤ (1-C*β)*k)
    (hocc : ∀ i < 2*q*k, (1-β)*v ≤ mass S (u+i*v) v)
    (F : ℤ → ℝ) (hF : ∀ x ∈ S, 0≤F x ∧ F x≤H)
    (hgap : ∀ x∈S.image ((↑) : ℕ → ℤ), ∀ h : ℕ, 0<h →
      x-(h:ℤ)∈S.image ((↑) : ℕ → ℤ) → x+(h:ℤ)∈S.image ((↑) : ℕ → ℤ) →
      1≤ secondDiff F x h) :
    (v:ℝ)^2 ≤ (C^2/(4*(C-2))+1)*H := by
  classical
  let B := 2*q*k
  let Z := S.image ((↑) : ℕ → ℤ)
  let I := Ico (u:ℤ) ((u:ℤ)+(B:ℤ)*v)
  let T := Z ∩ I
  have hloc (a w : ℕ) (ha : u≤a) (he : a+w≤u+B*v) :
      let cell := Ico (a:ℤ) ((a:ℤ)+w)
      ((I \ T) ∩ cell).card + mass S a w = w := by
    dsimp only
    let cell := Ico (a:ℤ) ((a:ℤ)+w)
    have sub : cell ⊆ I := by
      apply Ico_subset_Ico
      · exact_mod_cast ha
      · exact_mod_cast he
    have eq : T ∩ cell = Z ∩ cell := by
      ext x
      simp only [T,mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,sub h.2⟩,h.2⟩⟩
    have cc : cell.card=w := by simp [cell]
    have h := holes_card (T := T) sub
    rw [eq,cc] at h
    rwa [←cast_mass S a w]
  have hc (i : ℕ) (hi : i<B) :
      (((I \ T) ∩ Ico ((u:ℤ)+(i:ℤ)*v) ((u:ℤ)+((i+1:ℕ):ℤ)*v)).card:ℝ) ≤ β*v := by
    have he : u+i*v+v ≤ u+B*v := by
      have ht := Nat.mul_le_mul_right v (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at ht
      omega
    have hx := hloc (u+i*v) v (by omega) he
    push_cast at hx
    have ee : (u:ℤ)+((i+1:ℕ):ℤ)*v=(u:ℤ)+i*v+v := by push_cast; ring
    rw [ee]
    have eqr := congrArg (fun a : ℕ => (a:ℝ)) hx
    push_cast at eqr
    nlinarith only [eqr,hocc i hi]
  have full : ((I \ T).card:ℝ) ≤ β*(2*q*k)*v := by
    have hx := hloc u (B*v) le_rfl le_rfl
    have hi : ((I \ T) ∩ I) = I \ T := inter_eq_left.mpr sdiff_subset
    change _ + _ = _ at hx
    push_cast at hx
    change ((I \ T) ∩ I).card + mass S u (B*v) = B*v at hx
    rw [hi] at hx
    have hm := sum_le_sum (s := range B) (fun i hi => hocc i (mem_range.mp hi))
    simp only [sum_const,card_range,nsmul_eq_mul,← Nat.cast_sum,sum_cell_mass] at hm
    have hz := congrArg (fun a : ℕ => (a:ℝ)) hx
    push_cast at hz
    dsimp only [B] at hm hz
    push_cast at hm hz
    nlinarith only [hm,hz]
  have hj : q*k<B := by dsimp [B]; nlinarith [Nat.mul_pos (by omega : 0<q) (by omega : 0<k)]
  have his := hocc (q*k) hj
  have pos : 0<(1-β)*(v:ℝ) := by positivity
  have nonempty : (S ∩ Ico (u+q*k*v) (u+q*k*v+v)).Nonempty := by
    apply card_pos.mp
    exact_mod_cast pos.trans_le his
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨hxs,hxI⟩ := mem_inter.mp hx
  obtain ⟨xl,xr⟩ := mem_Ico.mp hxI
  have hend : u+q*k*v+v≤u+B*v := by
    have hm := Nat.mul_le_mul_right v (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at hm
    omega
  have xt : (x:ℤ)∈T := mem_inter.mpr ⟨mem_image.mpr ⟨x,hxs,rfl⟩,mem_Ico.mpr
    ⟨by exact_mod_cast (show u≤x by omega),by exact_mod_cast xr.trans_le hend⟩⟩
  apply local_height (T := T) (u := (u:ℤ)) hq hk hv hβ hC hcoef hmargin hklarge
    inter_subset_right full hc ⟨_,xt,by exact_mod_cast xl,by exact_mod_cast xr⟩ F
  · intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp (mem_inter.mp hz).1
    exact hF n hn
  · intro z hz h hm
    exact hgap z (mem_inter.mp hz).1 h hm.1 (mem_inter.mp hm.2.1).1
      (mem_inter.mp hm.2.2.1).1

/-- Above density one half, a unit midpoint gap requires quadratic range. -/
theorem dense_height {α : ℝ} (hα : 1/2<α) (hα' : α≤1) :
    ∃ c : ℝ, 0<c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset ℕ,
      α*(N:ℝ)≤ mass S 0 N → ∀ (F : ℤ → ℝ) (H : ℝ),
      (∀ x∈S, 0≤F x ∧ F x≤H) →
      (∀ x∈S.image ((↑) : ℕ → ℤ), ∀ h : ℕ, 0<h →
        x-(h:ℤ)∈S.image ((↑) : ℕ → ℤ) → x+(h:ℤ)∈S.image ((↑) : ℕ → ℤ) →
        1≤ secondDiff F x h) →
      c*(N:ℝ)^2 ≤ H := by
  let β := (3/2-α)/2
  let C := 2+(1/2-β)
  have b0 : 0≤β := by dsimp [β]; linarith
  have b1 : β<1/2 := by dsimp [β]; linarith
  have hC : 2<C := by dsimp [C]; linarith
  have hA : 0<1-C*β := by dsimp [C]; nlinarith [sq_nonneg (1/2-β)]
  obtain ⟨q,hq₀⟩ := exists_nat_gt (1/(1-2*β))
  have qm : 1<(1-2*β)*(q:ℝ) := by
    have := (div_lt_iff₀ (show 0<1-2*β by linarith)).mp hq₀
    linarith
  have hq : 1≤q := by by_contra! h; interval_cases q; norm_num at qm
  obtain ⟨k,hk₀⟩ := exists_nat_gt ((2+4*C*β*q)/(1-C*β))
  have km : 2+4*C*β*q ≤ (1-C*β)*k := by
    have := (div_lt_iff₀ hA).mp hk₀
    linarith
  have hk : 1≤k := by
    by_contra! h
    interval_cases k
    norm_num at km
    nlinarith [mul_nonneg (mul_nonneg (show 0≤4*C by linarith) b0) (Nat.cast_nonneg q)]
  obtain ⟨D,N₀,hD⟩ := eventually_dense_cells (2*q*k) (by nlinarith [Nat.mul_le_mul hq hk])
    (α := α) (β := 1-β) (by linarith) (by dsimp [β]; linarith)
  let M := C^2/(4*(C-2))+1
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨1/(((D:ℝ)+1)^2*M), by positivity, N₀, ?_⟩
  intro N hN S hs F H hf hgap
  obtain ⟨u,v,hv,hvN,_,hcell⟩ := hD N hN S hs
  have hc := nat_height hq hk hv b0 (by linarith) hC hA qm km hcell F hf hgap
  have hfit : (N:ℝ)≤((D:ℝ)+1)*v := by
    have ht : (N:ℝ) ≤ D*v := by exact_mod_cast hvN
    nlinarith only [ht,(Nat.cast_nonneg v : (0:ℝ)≤v)]
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg N : (0:ℝ)≤N) hfit 2
  rw [one_div, ← div_eq_inv_mul]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (((D:ℝ)+1)*v)^2 := hsq
    _ = ((D:ℝ)+1)^2*(v:ℝ)^2 := mul_pow _ _ _
    _ ≤ ((D:ℝ)+1)^2*(M*H) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = _ := by ring

end Erdos142DenseMidpoint
