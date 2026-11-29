import Erdos142ColoredPacking
import Erdos142ColoredOrbitCover
import Erdos142OrbitApproximation

/-! Prime-order multiplicative symmetry with an absolute number of bins
per site of a colored additive cover. -/
noncomputable section
namespace Erdos142PrimePacking
open Finset Erdos142General Erdos142General.Folds Erdos142ColoredOrbitCover
open Erdos142ColoredPacking Erdos142OrbitApproximation
open scoped Classical
variable {h p : ℕ} [Fact p.Prime]

/-- Transfer a colored exponent cover to the multiplicative orbit. -/
theorem transfer {k M K : ℕ} (hk : 3≤k) (hh : h.Prime) (g : ZMod p) (hg : IsPrimitiveRoot g h)
    (C : Cover h) (proper : C.sites.card<h)
    (ψ : Fin 64→ℂ) {δ:ℝ} (dp : 0<δ) (unit : ∀i, ‖ψ i‖=1)
    (gap : ∀ i j l, ¬(i=j ∧ l=j) → 8*δ<‖ψ i*ψ l-ψ j*ψ j‖)
    (mp : 0<M) (step : 2*Real.pi/(M:ℝ)≤δ)
    (kp : 0<K) (width : 2*((h-1:ℕ):ℝ)≤K*δ^2) (large : ((h-1)*K)^(h-1)<p) :
    ∃A : Finset (ZMod p), Free k A ∧ A.image (g*·)=A ∧
      h*r k (p/2)≤M^C.sites.card*A.card := by
  letI : NeZero h := ⟨hh.ne_zero⟩
  let q (e : ZMod h) := g^e.val
  have inj : Function.Injective q := fun a b eq =>
    (ZMod.val_injective h) (hg.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) eq)
  have hom (a b : ZMod h) : q a*q b=q (a+b) := by
    dsimp [q]
    rw [←pow_add,ZMod.val_add,show g^((a.val+b.val)%h)=g^(a.val+b.val) by
      simpa only [←hg.eq_orderOf] using pow_mod_orderOf g (a.val+b.val)]
  let T := (univ : Finset (ZMod h)).image q
  let L := C.sites.image q
  let rep := Function.invFun q
  have left (a : ZMod h) : rep (q a)=a := Function.leftInverse_invFun inj _
  have right {S : Finset (ZMod h)} (a : ZMod p) (ha:a∈S.image q) : q (rep a)=a := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    rw [left]
  let f (x : L) := ψ (C.color (rep x.val))
  have app (θ : L→ℂ) (nu : ∀u, ‖θ u‖=1) : ∃v:ZMod p,∀u:L, ‖ZMod.stdAddChar (u.val*v)-θ u‖≤δ := by
    let θ' (x:C.sites) := θ ⟨q x.val,mem_image_of_mem _ x.property⟩
    obtain ⟨v,fit⟩ := prime_orbit hh hg C.sites proper θ' (fun _ => nu _) kp dp width large
    refine ⟨v,?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact fit ⟨a,ha⟩
  have cov (i j l:T) (mixed:¬(i=j ∧ l=j)) : ∃γ:ZMod p,
      ∃hi:γ*i.val∈L, ∃hj:γ*j.val∈L, ∃hl:γ*l.val∈L,
      8*δ<‖f ⟨_,hi⟩*f ⟨_,hl⟩-f ⟨_,hj⟩*f ⟨_,hj⟩‖ := by
    let a := rep i.val
    let b := rep j.val
    let c := rep l.val
    have ia : q a=i.val := right _ i.property
    have jb : q b=j.val := right _ j.property
    have lc : q c=l.val := right _ l.property
    have mv : ¬(a=b ∧ c=b) := fun e => mixed ⟨Subtype.ext (ia.symm.trans ((congrArg q e.1).trans jb)),
      Subtype.ext (lc.symm.trans ((congrArg q e.2).trans jb))⟩
    have find : ∃t, a+t∈C.sites ∧ b+t∈C.sites ∧ c+t∈C.sites ∧
        ¬(C.color (a+t)=C.color (b+t) ∧ C.color (c+t)=C.color (b+t)) := by
      by_cases eq : a=b
      · obtain ⟨t,ct,bt,at',ne⟩ := C.covers c b a (fun e => mv ⟨eq,e⟩)
        exact ⟨t,at',bt,ct,fun e => ne e.2⟩
      · obtain ⟨t,at',bt,ct,ne⟩ := C.covers a b c eq
        exact ⟨t,at',bt,ct,fun e => ne e.1⟩
    obtain ⟨t,at',bt,ct,diff⟩ := find
    have ei : q t*i.val=q (a+t) := by rw [←ia,mul_comm,hom]
    have ej : q t*j.val=q (b+t) := by rw [←jb,mul_comm,hom]
    have el : q t*l.val=q (c+t) := by rw [←lc,mul_comm,hom]
    refine ⟨q t,ei ▸ mem_image_of_mem _ at',ej ▸ mem_image_of_mem _ bt,el ▸ mem_image_of_mem _ ct,?_⟩
    dsimp only [f]
    simpa only [ei,ej,el,left] using gap _ _ _ diff
  have nz : g≠0 := (hg.isUnit hh.ne_zero).ne_zero
  have units (u:T) : u.val≠0 := by
    rw [←right _ u.property]
    exact pow_ne_zero _ nz
  obtain ⟨A,af,size,st⟩ := pack hk mp step T L f (fun _ => unit _) units app cov
  have stable (t:ZMod p) (ht:t∈T) : g*t∈T := by
    have o : q 1=g := by simp [q,ZMod.val_one'' hh.ne_one]
    rw [←o,←right _ ht,hom]
    exact mem_image_of_mem _ (mem_univ _)
  refine ⟨A,af,st g nz stable,?_⟩
  simpa only [T,L,card_image_of_injective _ inj,card_univ,ZMod.card] using size

/-- There are absolute integer constants. An orbit of sufficiently large
prime order h costs at most M^s with s³≤C h². The field characteristic
threshold is explicit in h and the absolute constant D. -/
theorem invariant : ∃ M C D H : ℕ, 0<M ∧ 0<C ∧ 0<D ∧ ∀ {h p k : ℕ} [Fact p.Prime],
    h.Prime → H≤h → 3≤k → ∀g:ZMod p, IsPrimitiveRoot g h → (D*h^2)^h<p →
    ∃s:ℕ, s^3≤C*h^2 ∧ ∃A:Finset (ZMod p), Free k A ∧ A.image (g*·)=A ∧
      h*r k (p/2)≤M^s*A.card := by
  obtain ⟨ψ,δ,dp,unit,gap⟩ := palette
  obtain ⟨M,mb⟩ := exists_nat_gt (2*Real.pi/δ)
  have mr : (0:ℝ)<M := (by positivity : 0≤2*Real.pi/δ).trans_lt mb
  have mp : 0<M := by exact_mod_cast mr
  have step : 2*Real.pi/(M:ℝ)≤δ := (div_le_iff₀ mr).mpr (by
    have := (div_lt_iff₀ dp).mp mb; linarith)
  obtain ⟨D,db⟩ := exists_nat_gt (2/δ^2)
  have dr : (0:ℝ)<D := (by positivity : 0≤2/δ^2).trans_lt db
  have dn : 0<D := by exact_mod_cast dr
  have scale := (div_lt_iff₀ (sq_pos_of_pos dp)).mp db
  obtain ⟨C,H,cover⟩ := exists_cover
  refine ⟨M,C+1,D,max H (C+1),mp,Nat.succ_pos _,dn,?_⟩
  intro h p k inst hh high hk g hg large
  obtain ⟨U,ub⟩ := cover h ((le_max_left ..).trans high)
  have ch : C<h := (le_max_right ..).trans high
  have proper : U.sites.card<h := by
    by_contra! ge
    have a := Nat.pow_le_pow_left ge 3
    have b := Nat.mul_lt_mul_of_pos_right ch (pow_pos hh.pos 2)
    nlinarith only [a,b,ub]
  have kp : 0<D*h := Nat.mul_pos dn hh.pos
  have width : 2*((h-1:ℕ):ℝ)≤(D*h:ℕ)*δ^2 := by
    have le : ((h-1:ℕ):ℝ)≤h := by exact_mod_cast Nat.sub_le h 1
    push_cast
    nlinarith only [le,mul_le_mul_of_nonneg_right scale.le (Nat.cast_nonneg h)]
  have big : ((h-1)*(D*h))^(h-1)<p := by
    apply lt_of_le_of_lt _ large
    have b : (h-1)*(D*h)≤D*h^2 := by
      simpa [pow_two,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_right (D*h) (Nat.sub_le h 1)
    exact (Nat.pow_le_pow_left b _).trans (Nat.pow_le_pow_right (Nat.mul_pos dn (pow_pos hh.pos 2)) (Nat.sub_le h 1))
  refine ⟨U.sites.card,ub.trans (Nat.mul_le_mul_right _ (Nat.le_succ C)),?_⟩
  exact transfer hk hh g hg U proper ψ dp unit gap mp step kp width big

end Erdos142PrimePacking
