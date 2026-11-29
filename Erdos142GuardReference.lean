import Erdos142OrbitGuard
import Erdos142ReferencePlateau

/-! Disjoint prime-orbit tags have a broad endpoint reference with a large
symmetric core and an explicitly counted, narrower midpoint reference. -/
noncomputable section
namespace Erdos142GuardReference
open Finset ZMod Erdos142BohrGeometry Erdos142OrbitGuard
open scoped Pointwise Classical
variable {p : ℕ} [Fact p.Prime]

private def χ (k x : ZMod p) : ℂ := stdAddChar (k*x)

private theorem triangle (x y z : ℂ) : ‖x-z‖≤‖x-y‖+‖y-z‖ := by simpa only [dist_eq_norm] using dist_triangle x y z

private theorem chi_ne (k x : ZMod p) : stdAddChar (k*x)≠0 := by
  intro eq
  have z := AddChar.norm_apply stdAddChar (k*x)
  simp [eq] at z

private theorem reflected_phase (k c x : ZMod p) {a : ℂ} (an : ‖a‖=1) :
    ‖χ k (c+c-x)-a‖=‖χ k x-χ k c^2/a‖ := by
  have nz (u : ZMod p) : χ k u≠0 := chi_ne _ _
  have az : a≠0 := fun eq=>by simp [eq] at an
  have eq : (χ k (c+c-x)-a)*χ k x= -a*(χ k x-χ k c^2/a) := by
    simp only [χ,mul_sub,mul_add,AddChar.map_sub_eq_div,AddChar.map_add_eq_mul]
    field_simp [show stdAddChar (k*x)≠0 from nz x,az]; ring
  simpa [norm_mul,χ,AddChar.norm_apply,an] using congrArg norm eq

private theorem reflect_near (k c x : ZMod p) {a : ℂ} (an : ‖a‖=1) {s : ℝ}
    (near : ‖χ k x-a‖≤ s) (center : ‖χ k c-a‖≤ s) : ‖χ k (c+c-x)-a‖≤3*s := by
  rw [reflected_phase k c x an]
  have az : a≠0 := fun eq=>by simp [eq] at an
  have eq : a-χ k c^2/a=(a-χ k c)*(a+χ k c)/a := by field_simp; ring
  have b := (norm_add_le a (χ k c)).trans_eq (by norm_num [χ,an,AddChar.norm_apply] : ‖a‖+‖χ k c‖=(2:ℝ))
  have tri := triangle (χ k x) a (χ k c^2/a)
  rw [eq,norm_div,norm_mul,an,div_one,norm_sub_rev a] at tri
  nlinarith only [tri,near,mul_le_mul_of_nonneg_left b (norm_nonneg (χ k c-a)),center]

private theorem path (U Γ : Finset (ZMod p)) {r : ℝ} (_rn : 0≤r) (j : ℕ) (x : ZMod p)
    (hit : x∈(fun V : Finset (ZMod p)=>V+bohr Γ r)^[j] U) :
    ∃u∈U,x-u∈bohr Γ (j*r) := by
  induction j generalizing x with
  | zero => exact ⟨x,hit,by rw [sub_self,Nat.cast_zero,zero_mul]; exact zero_mem Γ le_rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at hit
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hit
    obtain ⟨u,hu,small⟩ := ih _ ha
    refine ⟨u,hu,?_⟩
    simpa only [show a+b-u=(a-u)+b by abel,Nat.cast_succ,add_mul,one_mul] using add_mem small hb

set_option maxHeartbeats 650000 in
/-- The original guard radius is ρ. Radius s is used only to select the seed
and its center. Every midpoint reflects at least half the broad reference back
into itself, and the resulting sets still satisfy the original tag guard. -/
theorem prime_reference {h K M m : ℕ} (hh : h.Prime) {g : ZMod p} (hg : IsPrimitiveRoot g h)
    (sites : Finset (ZMod h)) (θ : sites→ℂ) (taboo : Finset ℂ)
    (unit : ∀i,‖θ i‖=1) (ut : ∀τ∈taboo,‖τ‖=1) (room : sites.card+1<h)
    (large : ((h-1)*K)^(h-1)<p) {s r ρ : ℝ} (sp : 0<s) (rp : 0<r) (r1 : r≤1)
    (mp : 0<M) (fit : M≤K) (width : 8*(sites.card:ℝ)≤K*s^2)
    (fee : 32*h*taboo.card≤M) (layers : 2*K^sites.card≤2^m) (steps : 0< m)
    (active : 3*s+4*Real.pi*m*r≤ρ) (inactive : 3*ρ+4*Real.pi*m*r≤1/(2*(M:ℝ))) :
    ∃U₀ U₁ V : Finset (ZMod p), U₁⊆U₀ ∧ V⊆U₀ ∧ U₀.card≤2*V.card ∧ p≤2*K^sites.card*V.card ∧
      (r/4)^h*(p:ℝ)≤U₁.card ∧ (∀y∈U₁,∀x∈V,2*y-x∈U₀) ∧ ∀x∈U₀,
      (∀i : sites,‖stdAddChar (g^i.val.val*x)-θ i‖≤ρ) ∧
      (∀i : ZMod h,i∉sites→∀τ∈taboo,3*ρ<‖stdAddChar (g^i.val*x)-τ‖) := by
  let _ : NeZero h := ⟨hh.ne_zero⟩
  let freq (i : ZMod h) := g^i.val
  let Γ := univ.image freq
  have fk (i) : freq i∈Γ := mem_image_of_mem _ (mem_univ i)
  obtain ⟨B,bc,good⟩ := prime_guarded hh hg sites θ taboo unit ut room large sp mp fit width
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right h (by decide : 16≤32))).trans fee)
  have bn : B.Nonempty := by by_contra! empty; simp [empty,NeZero.ne p] at bc
  obtain ⟨c,hc⟩ := bn
  let test (k : ZMod p) (a : Bool × ℂ) := if a.1 then χ k c^2/a.2 else a.2
  let P : Finset (Bool × ℂ) := univ ×ˢ taboo
  have uu (k) (a) (ha : a∈P) : ‖test k a‖=1 := by
    have z := ut a.2 (mem_product.mp ha).2
    dsimp only [test]; split_ifs <;> simp [χ,norm_pow,AddChar.norm_apply,z]
  have fee' : 16*h*P.card≤M := by
    simpa only [P,card_product,card_univ,Fintype.card_bool,Nat.mul_assoc,show 32=16*2 by decide,
      Nat.mul_comm 2 h,Nat.mul_left_comm] using fee
  obtain ⟨G,gg,ok⟩ := prime_guarded_family hh hg sites θ P test unit uu room large sp mp fit width fee'
  let U := insert c (G ∪ G.image (fun x=>c+c-x))
  have cu : c∈U := mem_insert_self ..
  have GI : G⊆U := fun x hx=>mem_insert_of_mem (mem_union_left _ hx)
  have sym : ∀x∈U,c+c-x∈U := by
    intro x hx
    rcases mem_insert.mp hx with rfl|both
    · simpa using cu
    rcases mem_union.mp both with l|r
    · exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ l))
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp r; simpa using GI hz
  have pre (x) (hx : x∈U) : (∀i : sites,‖χ (freq i.val) x-θ i‖≤3*s) ∧
      ∀i : ZMod h,i∉sites→∀τ∈taboo,1/(2*(M:ℝ))<‖χ (freq i) x-τ‖ := by
    rcases mem_insert.mp hx with eq|both
    · subst x
      exact ⟨fun i=>((good c hc).1 i).trans (by linarith),(good c hc).2⟩
    rcases mem_union.mp both with l|r'
    · refine ⟨fun i=>((ok x l).1 i).trans (by linarith),?_⟩
      intro i hi τ ht
      exact (ok x l).2 i hi (false,τ) (mem_product.mpr ⟨mem_univ _,ht⟩)
    · obtain ⟨z,hz,eq⟩ := mem_image.mp r'
      subst x
      refine ⟨fun i=>reflect_near _ _ _ (unit i) ((ok z hz).1 i) ((good c hc).1 i),?_⟩
      intro i hi τ hτ
      rw [reflected_phase _ _ _ (ut _ hτ)]
      exact (ok z hz).2 i hi (true,τ) (mem_product.mpr ⟨mem_univ _,hτ⟩)
  let C := (bohr Γ r).image (c+·)
  have near (y) (hy : y∈C) : y-c∈bohr Γ (2*r) ∧ (y-c)+(y-c)∈bohr Γ (2*r) := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    simp only [add_sub_cancel_left]
    exact ⟨bohr_mono Γ (by linarith) hz,by simpa [two_mul] using add_mem hz hz⟩
  have big : Fintype.card (ZMod p)≤2^m*U.card := by
    rw [ZMod.card]; exact gg.trans (Nat.mul_le_mul layers (card_le_card GI))
  obtain ⟨U₀,V,vsub,csub,us,core,total,refl⟩ := Erdos142ReferencePlateau.choose U (bohr Γ (2*r)) C c cu
    (zero_mem _ (by positivity)) sym (fun z hz=>neg_mem.mpr hz) near steps big
  refine ⟨U₀,C,V,csub,vsub,core,gg.trans (Nat.mul_le_mul_left _ ((card_le_card GI).trans us)),?_,
    fun y hy x hx=>by simpa only [two_mul] using refl y hy x hx,?_⟩
  · have cb : Γ.card≤h := card_image_le.trans (by simp)
    have vol := card_lower Γ rp r1
    rw [show C.card=(bohr Γ r).card from card_image_of_injective _ (add_right_injective c)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity : 0≤r/4) (by linarith) cb)
      (Nat.cast_nonneg p)).trans vol
  · intro x hx
    obtain ⟨u,hu,small⟩ := path U Γ (by positivity : 0≤2*r) m x (total hx)
    have dist (i : ZMod h) : ‖χ (freq i) x-χ (freq i) u‖≤4*Real.pi*m*r := by
      have t := character_bound (fk i) small
      have eq : χ (freq i) x-χ (freq i) u=(χ (freq i) (x-u)-1)*χ (freq i) u := by
        simp only [χ,sub_mul,one_mul,mul_sub,AddChar.map_sub_eq_div,div_mul_cancel₀ _ (chi_ne _ _)]
      rw [eq,norm_mul,show ‖χ (freq i) u‖=1 from AddChar.norm_apply ..,mul_one]
      exact t.trans_eq (by ring)
    refine ⟨fun i=>((triangle _ (χ (freq i.val) u) _).trans (add_le_add (dist i.val) ((pre _ hu).1 i))).trans
      (by linarith),?_⟩
    intro i hi τ ht
    have ub := (pre _ hu).2 i hi τ ht
    have tri := triangle (χ (freq i) u) (χ (freq i) x) τ
    rw [norm_sub_rev (χ (freq i) u) (χ (freq i) x)] at tri
    change 3*ρ<‖χ (freq i) x-τ‖
    linarith [dist i]

end Erdos142GuardReference
