import Erdos142ColoredOrbitCover
import Erdos142OrbitSpectrum
import Erdos142Sifting

/-! Difference sets in the finite prime-field model with colored multiplicative
orbits. Common frequencies for a pair of blocks force every difference into
simultaneous narrow phase arcs. -/
noncomputable section
namespace Erdos142OrbitDifferences
open Finset Real Erdos142ColoredOrbitCover Erdos142OrbitSpectrum
open scoped Classical

variable {h p : ℕ}

private theorem all_three (K : Cover h) (nonempty : K.sites.Nonempty) (a b c : ZMod h) :
    ∃ t : ZMod h, a+t∈K.sites ∧ b+t∈K.sites ∧ c+t∈K.sites := by
  by_cases ab : a=b
  · subst b
    by_cases ac : a=c
    · subst c
      obtain ⟨v,hv⟩ := nonempty
      exact ⟨v-a,by simpa using hv,by simpa using hv,by simpa using hv⟩
    · obtain ⟨t,ha,hc,_,_⟩ := K.covers a c a ac
      exact ⟨t,ha,ha,hc⟩
  · obtain ⟨t,ha,hb,hc,_⟩ := K.covers a b c ab
    exact ⟨t,ha,hb,hc⟩

variable [NeZero h]

def common (K : Cover h) (a b : ZMod h) : Finset (ZMod h) :=
  univ.filter (fun t => a+t∈K.sites ∧ b+t∈K.sites)

/-- The third tag ranges over the entire cyclic group, so every pair has many
common rotations even before the color is examined. -/
theorem common_count (K : Cover h) (nonempty : K.sites.Nonempty) (a b : ZMod h) :
    h≤(common K a b).card*K.sites.card := by
  let E := ((common K a b) ×ˢ K.sites).image (fun z : ZMod h × ZMod h => z.2-z.1)
  have all : E=univ := by
    apply eq_univ_of_forall
    intro c
    obtain ⟨t,ha,hb,hc⟩ := all_three K nonempty a b c
    exact mem_image.mpr ⟨(t,c+t),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha,hb⟩,hc⟩,by simp⟩
  have bound : E.card≤((common K a b) ×ˢ K.sites).card := card_image_le
  simpa only [all,card_univ,ZMod.card,card_product] using bound

variable [Fact p.Prime]

omit [Fact p.Prime] in
private theorem large_average (S : Finset (ZMod p)) (ne : S.Nonempty)
    (v : ZMod p→ℂ) (z : ℂ) (unit : ‖z‖=1) (close : ∀x∈S, ‖v x-z‖≤1/2) :
    (1:ℝ)/2≤‖(∑x∈S,v x)/(S.card:ℂ)‖ := by
  have cpos : 0<(S.card:ℝ) := by exact_mod_cast ne.card_pos
  have cn : (S.card:ℂ)≠0 := by exact_mod_cast ne.card_pos.ne'
  have dif : (∑x∈S,v x)/(S.card:ℂ)-z=(∑x∈S,(v x-z))/(S.card:ℂ) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    field_simp
  have sm : ‖(∑x∈S,v x)/(S.card:ℂ)-z‖≤1/2 := by
    rw [dif,norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ cpos).mpr
    calc
      _ ≤ ∑x∈S,‖v x-z‖ := norm_sum_le _ _
      _ ≤ ∑_x∈S,(1:ℝ)/2 := sum_le_sum close
      _ = _ := by simp; ring
  have tr := norm_sub_norm_le z ((∑x∈S,v x)/(S.card:ℂ))
  rw [norm_sub_rev,unit] at tr
  linarith

/-- An intersection of narrow translated arcs on dissociated frequencies
has exponentially small counting measure. -/
theorem arc_intersection (S Γ : Finset (ZMod p))
    (di : AddDissociated (↑Γ : Set (ZMod p)))
    (arc : ∀u∈Γ, ∃z:ℂ, ‖z‖=1 ∧ ∀x∈S, ‖ZMod.stdAddChar (u*x)-z‖≤1/2) :
    (S.card:ℝ)≤p*exp (-(Γ.card:ℝ)/8) := by
  by_cases ss : S.Nonempty
  · have fib (y : ZMod p) : (S.filter (fun x => -x=y)).card≤1 := by
      apply card_le_one.mpr
      intro x hx w hw
      exact neg_injective ((mem_filter.mp hx).2.trans (mem_filter.mp hw).2.symm)
    have bd := cyclic_map S (fun x => -x) fib Γ ss di (ξ:=1) one_ne_zero
    have lo (u : ZMod p) (hu : u∈Γ) :
        (1:ℝ)/4≤‖cyclicMap S (fun x => -x) (u*1)‖^2 := by
      obtain ⟨z,zu,cl⟩ := arc u hu
      have lower := large_average S ss (fun x => ZMod.stdAddChar (u*x)) z zu cl
      simp only [cyclicMap,mul_one,mul_comm _ u,mul_neg,neg_neg]
      nlinarith only [lower,sq_nonneg (‖(∑x∈S,ZMod.stdAddChar (u*x))/(S.card:ℂ)‖-1/2)]
    have sumlo : (Γ.card:ℝ)/4≤2*log ((p:ℝ)/S.card) := by
      calc
        _ = ∑_u∈Γ,(1:ℝ)/4 := by simp; ring
        _ ≤ _ := (sum_le_sum lo).trans (by simpa only [Nat.cast_one,one_mul] using bd)
    have sp : 0<(S.card:ℝ) := by exact_mod_cast ss.card_pos
    have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have x := exp_le_exp.mpr (show (Γ.card:ℝ)/8≤log ((p:ℝ)/S.card) by linarith)
    rw [exp_log (div_pos pp sp),le_div_iff₀ sp] at x
    rw [neg_div,exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    simpa [mul_comm] using x
  · have e := not_nonempty_iff_eq_empty.mp ss
    rw [e,card_empty,Nat.cast_zero]
    positivity

private theorem ratio_error {x y u v : ℂ} (yn : ‖y‖=1) (un : ‖u‖=1) (vn : ‖v‖=1)
    (hx : ‖x-u‖≤1/4) (hy : ‖y-v‖≤1/4) : ‖x/y-u/v‖≤1/2 := by
  have ynz : y≠0 := by intro e; simp [e] at yn
  have vnz : v≠0 := by intro e; simp [e] at vn
  have eq : x/y-u/v=((x-u)*v+u*(v-y))/(y*v) := by field_simp; ring
  rw [eq,norm_div,norm_mul,yn,vn,one_mul,div_one]
  have upper := norm_add_le ((x-u)*v) (u*(v-y))
  rw [norm_mul,norm_mul,un,vn,mul_one,one_mul,norm_sub_rev v y] at upper
  linarith

/-- The distinct differences of a finite set. -/
def differences {G : Type*} [AddGroup G] [DecidableEq G] (A : Finset G) : Finset G :=
  (A ×ˢ A).image (fun z : G × G => z.1-z.2)

/-- The set in the colored orbit construction has a sparse difference set.
The hypotheses specify its containing phase cells and signed independence of
all but one orbital frequency. The input set may be an arbitrary subset of
the occupied cells. -/
theorem sparse_differences (K : Cover h) (nonempty : K.sites.Nonempty)
    (ω : ZMod h → ZMod p) (inj : Function.Injective ω) (unused : ZMod h)
    (di : AddDissociated (↑((univ.erase unused).image ω) : Set (ZMod p)))
    (A : Finset (ZMod p)) (phase : ZMod h → ℂ) (unit : ∀a, ‖phase a‖=1)
    (cover : ∀x∈A, ∃a:ZMod h, ∀t, a+t∈K.sites →
      ‖ZMod.stdAddChar (ω t*x)-phase (a+t)‖≤1/4) :
    ((differences A).card:ℝ)≤(h:ℝ)^2*p*exp (-((h/K.sites.card-1:ℕ):ℝ)/8) := by
  let tags := fun (a b : ZMod h) => (common K a b).erase unused
  let cell (v : ZMod h × ZMod h) := (univ : Finset (ZMod p)).filter (fun d =>
    ∀t∈tags v.1 v.2,
      ‖ZMod.stdAddChar (ω t*d)-phase (v.1+t)/phase (v.2+t)‖≤1/2)
  let n := h/K.sites.card-1
  have slice (v : ZMod h × ZMod h) : ((cell v).card:ℝ)≤p*exp (-(n:ℝ)/8) := by
    let Γ := (tags v.1 v.2).image ω
    have ds : AddDissociated (↑Γ : Set (ZMod p)) := by
      apply di.subset
      intro u hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨t,mem_erase.mpr ⟨(mem_erase.mp ht).1,mem_univ _⟩,rfl⟩
    have lower : n≤Γ.card := by
      have all := common_count K nonempty v.1 v.2
      have reduced := Nat.div_le_div_right (c:=K.sites.card) all
      have pos := nonempty.card_pos
      rw [Nat.mul_div_cancel _ pos] at reduced
      dsimp [Γ,tags,n]
      rw [card_image_of_injective _ inj]
      by_cases hu : unused∈common K v.1 v.2
      · rw [card_erase_of_mem hu]; omega
      · rw [erase_eq_of_notMem hu]; omega
    apply (arc_intersection (cell v) Γ ds ?_).trans
    · gcongr
    · intro u hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
      exact ⟨phase (v.1+t)/phase (v.2+t),by rw [norm_div,unit,unit,div_one],
        fun d hd => (mem_filter.mp hd).2 t ht⟩
  have sub : differences A ⊆ univ.biUnion cell := by
    intro z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨a,ca⟩ := cover x hx
    obtain ⟨b,cb⟩ := cover y hy
    refine mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro t ht
    obtain ⟨atK,btK⟩ := (mem_filter.mp (mem_erase.mp ht).2).2
    change ‖ZMod.stdAddChar (ω t*(x-y))-phase (a+t)/phase (b+t)‖≤1/2
    rw [mul_sub,AddChar.map_sub_eq_div]
    exact ratio_error (AddChar.norm_apply ..) (unit _) (unit _) (ca t atK) (cb t btK)
  have total := (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ ∑v : ZMod h × ZMod h, ((cell v).card:ℝ) := by exact_mod_cast total
    _ ≤ ∑_v : ZMod h × ZMod h, (p:ℝ)*exp (-(n:ℝ)/8) := sum_le_sum (fun v _ => slice v)
    _ = _ := by simp [ZMod.card,Fintype.card_prod,n]; ring

/-- Few pairs from any chosen subset B of A can have a small difference
count in A if the support of B−B is sparse. -/
theorem weak_pairs {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B A : Finset G} (sub : B⊆A) (T : ℕ) :
    ((B ×ˢ B).filter (fun z => Erdos142Sifting.diffCount A (z.1-z.2)≤T)).card≤
      (differences B).card*T := by
  let f (z : G × G) := z.1-z.2
  let E := (B ×ˢ B).filter (fun z => Erdos142Sifting.diffCount A (f z)≤T)
  have maps : ∀x∈E,f x∈differences B := fun x hx =>
    mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩
  have fibers (d : G) : (E.filter (fun z => f z=d)).card≤T := by
    by_cases hf : (E.filter (fun z => f z=d)).Nonempty
    · obtain ⟨⟨a,b⟩,vv⟩ := hf
      obtain ⟨e,eq⟩ := mem_filter.mp vv
      have small := (mem_filter.mp e).2
      rw [eq] at small
      apply le_trans ?_ small
      apply card_le_card_of_injOn (fun z => z.2)
      · intro z hz
        obtain ⟨he,hd⟩ := mem_filter.mp hz
        obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp he).1
        apply mem_filter.mpr
        refine ⟨sub h₂,?_⟩
        rw [←hd]
        simpa [f,add_comm] using sub h₁
      · rintro ⟨a,b⟩ ab ⟨c,d'⟩ cd same
        have eq₁ := (mem_filter.mp ab).2
        have eq₂ := (mem_filter.mp cd).2
        change b=d' at same
        subst d'
        exact Prod.ext (sub_left_inj.mp (eq₁.trans eq₂.symm)) rfl
    · simp [not_nonempty_iff_eq_empty.mp hf]
  calc
    _ = ∑d∈differences B,(E.filter (fun z => f z=d)).card := card_eq_sum_card_fiberwise maps
    _ ≤ ∑_d∈differences B,T := sum_le_sum (fun d _ => fibers d)
    _ = _ := by simp

end Erdos142OrbitDifferences
