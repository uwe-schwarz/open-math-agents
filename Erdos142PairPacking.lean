import Erdos142DyadicOrbit
import Erdos142ColoredPacking

/-! Only the first two rotated sensor sites have to be occupied. A third
site outside the support avoids the phases determined by their quotient. -/
noncomputable section
namespace Erdos142PairPacking
open Finset Erdos142General Erdos142General.Folds Erdos142PrimeOrbits
open scoped Classical

def forbidden {ι : Type*} [Fintype ι] (ψ : ι→ℂ) : Finset ℂ :=
  (univ : Finset (ι×ι)).image (fun ij => ψ ij.2*ψ ij.2/ψ ij.1)

theorem forbidden_size {ι : Type*} [Fintype ι] (ψ : ι→ℂ) :
    (forbidden ψ).card≤(Fintype.card ι)^2 := by
  simpa only [forbidden,card_univ,Fintype.card_prod,pow_two]
    using (card_image_le (s:=(univ:Finset (ι×ι))) (f:=fun ij=> ψ ij.2*ψ ij.2/ψ ij.1))

theorem forbidden_unit {ι : Type*} [Fintype ι] {ψ : ι→ℂ} (unit : ∀i, ‖ψ i‖=1)
    (z : ℂ) (hz:z∈forbidden ψ) : ‖z‖=1 := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hz
  simp [unit]

private theorem endpoint {a b c u v : ℂ} (ac : ‖c‖=1) (bb : ‖b‖=1) (vv : ‖v‖=1) (uu : ‖u‖=1)
    {ρ:ℝ} (ha:‖a-u‖≤ρ) (hb:‖b-v‖≤ρ) (eq:a*c=b*b) : ‖c-v*v/u‖≤3*ρ := by
  have nz : u≠0 := by intro e; rw [e,norm_zero] at uu; norm_num at uu
  have dist : ‖u*c-a*c‖≤ρ := by rw [←sub_mul,norm_mul,ac,mul_one,norm_sub_rev]; exact ha
  have dist' : ‖b*b-v*v‖≤2*ρ := by
    have eq' : b*b-v*v=(b-v)*b+v*(b-v) := by ring
    rw [eq']
    exact (norm_add_le ..).trans (by rw [norm_mul,norm_mul,bb,vv,mul_one,one_mul];linarith)
  have id : u*(c-v*v/u)=u*c-v*v := by field_simp [nz]
  have e := norm_sub_le_norm_sub_add_norm_sub (u*c) (a*c) (v*v)
  rw [←id,norm_mul,uu,one_mul] at e
  rw [eq] at dist e
  linarith

/-- The witness condition excludes every mixed-tag midpoint, including on the
full reference cell before any source is sampled. -/
theorem no_mixed_witness {p h : ℕ} [NeZero p] [NeZero h] (g : ZMod p) (hg : IsPrimitiveRoot g h)
    {ι : Type*} (sites : Finset (ZMod h)) (color : ZMod h→ι)
    (ψ : ι→ℂ) (unit : ∀i, ‖ψ i‖=1) (ρ : ℝ)
    (sep : ∀ i j l, i≠j → 4*ρ<‖ψ l-ψ j*ψ j/ψ i‖)
    (G : Finset (ZMod p))
    (active : ∀x∈G, ∀a∈sites, ‖ZMod.stdAddChar (g^a.val*x)-ψ (color a)‖≤ρ)
    (witness : ∀ z∈G, ∀ a b c : ZMod h, a≠b → ∃ t, a+t∈sites ∧ b+t∈sites ∧
      color (a+t)≠color (b+t) ∧ (c+t∈sites ∨ 3*ρ<‖ZMod.stdAddChar (g^(c+t).val*z)-
      ψ (color (b+t))*ψ (color (b+t))/ψ (color (a+t))‖))
    (a b c : ZMod h) (ab : a≠b) (x : ZMod p) (hx:x∈G) (y : ZMod p) (hy:y∈G)
    (z : ZMod p) (hz:z∈G) (rel : g^a.val*x+g^c.val*z=g^b.val*y+g^b.val*y) : False := by
  let f (a : ZMod h) := g^a.val
  have hom (a b : ZMod h) : f a*f b=f (a+b) := by
    dsimp [f]; rw [←pow_add,ZMod.val_add,show g^((a.val+b.val)%h)=g^(a.val+b.val) by
      simpa only [←hg.eq_orderOf] using pow_mod_orderOf g (a.val+b.val)]
  change f a*x+f c*z=f b*y+f b*y at rel
  obtain ⟨t,at',bt,ne,third⟩ := witness z hz a b c ab
  let ph (u : ZMod h) (w : ZMod p) := ZMod.stdAddChar (f (u+t)*w)
  have eq : ph a x*ph c z=ph b y*ph b y := by
    dsimp only [ph]; rw [←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul]
    apply congrArg ZMod.stdAddChar
    simp only [←hom]
    linear_combination f t*rel
  let u := ψ (color (a+t))
  let w := ψ (color (b+t))
  have near : ‖ph c z-w*w/u‖≤3*ρ := endpoint (AddChar.norm_apply ..) (AddChar.norm_apply ..)
    (unit _) (unit _) (active _ hx _ at') (active _ hy _ bt) eq
  rcases third with ct | ct
  · have small := active z hz _ ct
    change ‖ph c z-ψ (color (c+t))‖≤ρ at small
    rw [norm_sub_rev] at small
    have e := norm_sub_le_norm_sub_add_norm_sub (ψ (color (c+t))) (ph c z) (w*w/u)
    have far := sep _ _ (color (c+t)) ne
    change 4*ρ<‖ψ (color (c+t))-w*w/u‖ at far
    linarith
  · exact ct.not_ge near

/-- Pair guarding gives the exclusion using one finite forbidden palette. -/
theorem no_mixed {p h : ℕ} [NeZero p] [NeZero h] (g : ZMod p) (hg : IsPrimitiveRoot g h)
    {ι : Type*} [Fintype ι] (sites : Finset (ZMod h)) (color : ZMod h→ι)
    (hit : ∀a b : ZMod h,a≠b → ∃t,a+t∈sites ∧ b+t∈sites ∧ color (a+t)≠color (b+t))
    (ψ : ι→ℂ) (unit : ∀i, ‖ψ i‖=1) (ρ : ℝ)
    (sep : ∀ i j l, i≠j → 4*ρ<‖ψ l-ψ j*ψ j/ψ i‖)
    (G : Finset (ZMod p))
    (active : ∀x∈G, ∀a∈sites, ‖ZMod.stdAddChar (g^a.val*x)-ψ (color a)‖≤ρ)
    (inactive : ∀x∈G, ∀a∉sites, ∀z∈forbidden ψ, 3*ρ<‖ZMod.stdAddChar (g^a.val*x)-z‖)
    (a b c : ZMod h) (ab : a≠b) (x : ZMod p) (hx:x∈G) (y : ZMod p) (hy:y∈G)
    (z : ZMod p) (hz:z∈G) (rel : g^a.val*x+g^c.val*z=g^b.val*y+g^b.val*y) : False := by
  apply no_mixed_witness g hg sites color ψ unit ρ sep G active _ a b c ab x hx y hy z hz rel
  intro w hw a b c ne
  obtain ⟨t,ta,tb,diff⟩ := hit a b ne
  refine ⟨t,ta,tb,diff,?_⟩
  by_cases inside : c+t∈sites
  · exact Or.inl inside
  · exact Or.inr (inactive w hw _ inside _ (mem_image.mpr ⟨(color (a+t), color (b+t)),mem_univ _,rfl⟩))

set_option maxHeartbeats 800000 in
/-- Every source cap can be translated into the guard with the expected
cardinality. The rotated copies are disjoint and retain exact symmetry. -/
theorem pack_witness {p h k : ℕ} [NeZero p] [NeZero h] (hh : 1<h) (hk : 3≤k)
    (g : ZMod p) (hg : IsPrimitiveRoot g h)
    {ι : Type*} [Fintype ι] (sites : Finset (ZMod h)) (color : ZMod h→ι)
    (ψ : ι→ℂ) (unit : ∀i, ‖ψ i‖=1) (ρ : ℝ)
    (sep : ∀ i j l, i≠j → 4*ρ<‖ψ l-ψ j*ψ j/ψ i‖)
    (G : Finset (ZMod p))
    (active : ∀x∈G, ∀a∈sites, ‖ZMod.stdAddChar (g^a.val*x)-ψ (color a)‖≤ρ)
    (witness : ∀ z∈G, ∀ a b c : ZMod h, a≠b → ∃ t, a+t∈sites ∧ b+t∈sites ∧
      color (a+t)≠color (b+t) ∧ (c+t∈sites ∨ 3*ρ<‖ZMod.stdAddChar (g^(c+t).val*z)-
      ψ (color (b+t))*ψ (color (b+t))/ψ (color (a+t))‖)) :
    ∃A:Finset (ZMod p), Free k A ∧ A.image (g*·)=A ∧
      h*r k (p/2)*G.card≤p*A.card := by
  let f (a : ZMod h) := g^a.val
  have inj : Function.Injective f := fun i j eq =>
    ZMod.val_injective h (hg.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) eq)
  have hom (a b : ZMod h) : f a*f b=f (a+b) := by
    dsimp [f]; rw [←pow_add,ZMod.val_add,show g^((a.val+b.val)%h)=g^(a.val+b.val) by
      simpa only [←hg.eq_orderOf] using pow_mod_orderOf g (a.val+b.val)]
  let T := (univ : Finset (ZMod h)).image f
  have nt : T.card=h := by simp [T,card_image_of_injective _ inj]
  have gu : IsUnit g := hg.isUnit (by omega)
  have units (u:T) : IsUnit u.val := by
    obtain ⟨a,_,e⟩ := mem_image.mp u.property
    exact e ▸ gu.pow a.val
  obtain ⟨S,sf,sc⟩ := OrbitCaps.interval_fiber (k:=k) (by omega) (NeZero.pos p)
  obtain ⟨v,B,sub,avg,inside⟩ := Erdos142DyadicOrbit.translate_filter S G
  have no := no_mixed_witness g hg sites color ψ unit ρ sep G active witness
  have same (i j l:T) (x:ZMod p) (hx:x∈B) (y:ZMod p) (hy:y∈B) (z:ZMod p) (hz:z∈B)
      (rel:i.val*(v+x)+l.val*(v+z)=j.val*(v+y)+j.val*(v+y)) : i=j ∧ l=j := by
    obtain ⟨a,_,ea⟩ := mem_image.mp i.property
    obtain ⟨b,_,eb⟩ := mem_image.mp j.property
    obtain ⟨c,_,ec⟩ := mem_image.mp l.property
    rw [←ea,←eb,←ec] at rel
    constructor
    · by_contra bad
      exact no a b c (fun eq => bad (Subtype.ext (ea.symm.trans ((congrArg f eq).trans eb))))
        _ (inside _ hx) _ (inside _ hy) _ (inside _ hz) rel
    · by_contra bad
      exact no c b a (fun eq => bad (Subtype.ext (ec.symm.trans ((congrArg f eq).trans eb))))
        _ (inside _ hz) _ (inside _ hy) _ (inside _ hx) ((add_comm ..).trans rel)
  obtain ⟨A,fr,cn,st,_⟩ := unite_units_image hk T B v units (fun a d eq => sf a d (fun j hj => sub (eq j hj))) same
  have stable (t:ZMod p) (ht:t∈T) : g*t∈T := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    rw [show g=f 1 by simp [f,ZMod.val_one'' hh.ne'],hom]
    exact mem_image_of_mem _ (mem_univ _)
  refine ⟨A,fr,st g gu stable,?_⟩
  rw [cn,nt,←sc]
  nlinarith only [Nat.mul_le_mul_left h avg]

theorem pack {p h k : ℕ} [NeZero p] [NeZero h] (hh : 1<h) (hk : 3≤k)
    (g : ZMod p) (hg : IsPrimitiveRoot g h)
    {ι : Type*} [Fintype ι] (sites : Finset (ZMod h)) (color : ZMod h→ι)
    (hit : ∀a b : ZMod h, a≠b → ∃t, a+t∈sites ∧ b+t∈sites ∧ color (a+t)≠color (b+t))
    (ψ : ι→ℂ) (unit : ∀i, ‖ψ i‖=1) (ρ : ℝ)
    (sep : ∀ i j l, i≠j → 4*ρ<‖ψ l-ψ j*ψ j/ψ i‖)
    (G : Finset (ZMod p))
    (active : ∀x∈G, ∀a∈sites, ‖ZMod.stdAddChar (g^a.val*x)-ψ (color a)‖≤ρ)
    (inactive : ∀x∈G, ∀a∉sites, ∀z∈forbidden ψ, 3*ρ<‖ZMod.stdAddChar (g^a.val*x)-z‖) :
    ∃A:Finset (ZMod p), Free k A ∧ A.image (g*·)=A ∧
      h*r k (p/2)*G.card≤p*A.card := by
  apply pack_witness hh hk g hg sites color ψ unit ρ sep G active
  intro z hz a b c ne
  obtain ⟨t,ha,hb,d⟩ := hit a b ne
  refine ⟨t,ha,hb,d,?_⟩
  by_cases hc:c+t∈sites
  · exact Or.inl hc
  · exact Or.inr (inactive z hz _ hc _ (mem_image.mpr ⟨(color (a+t),color (b+t)),mem_univ _,rfl⟩))

end Erdos142PairPacking
