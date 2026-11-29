import Erdos142PencilDecoding
import Erdos142SumsetModel

/-! Exact volume allocation for source increments after averaging independent scalar
coordinates. Each scalar period is tested modulo all the observation directions that
have already been averaged uniformly. The cardinality ratios then telescope. -/
noncomputable section
namespace Erdos142QuotientPeriods
open Finset Erdos142PencilDecoding
open scoped Classical Pointwise

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]

/-- Add the entire scalar line through c to the observation window. -/
def sweep (c : V) (E : Finset V) : Finset V :=
  (E ×ˢ (univ : Finset F)).image (fun z => z.1+z.2 • c)

def periods (c : V) (E : Finset V) : Finset F :=
  univ.filter (fun s => ∃ a∈E, ∃ b∈E,s • c=a-b)

private theorem mem_sweep {c x : V} {E : Finset V} :
    x∈sweep (F:=F) c E ↔ ∃ a∈E, ∃ t : F,x=a+t • c := by
  constructor
  · rintro hx
    obtain ⟨⟨a,t⟩,hp,rfl⟩ := mem_image.mp hx
    exact ⟨a,(mem_product.mp hp).1,t,rfl⟩
  · rintro ⟨a,ha,t,rfl⟩
    exact mem_image.mpr ⟨(a,t),mem_product.mpr ⟨ha,mem_univ _⟩,rfl⟩

/-- Fibers of the map (a,t) ↦ a+t·c inject into the scalar period set. -/
theorem volume_step (c : V) (E : Finset V) :
    E.card*Fintype.card F ≤ (sweep (F:=F) c E).card*(periods (F:=F) c E).card := by
  classical
  let rep (x : V) : F := if hx : ∃ t : F,x-t • c∈E then hx.choose else 0
  have inside (x : V) (hx : x∈sweep (F:=F) c E) : x-rep x • c∈E := by
    obtain ⟨a,ha,t,eq⟩ := mem_sweep.mp hx
    have h : ∃ s : F,x-s • c∈E := ⟨t,by simpa [eq] using ha⟩
    simpa [rep,h] using h.choose_spec
  let code (z : V×F) : V×F := (z.1+z.2 • c,z.2-rep (z.1+z.2 • c))
  have embed := card_le_card_of_injOn (s:=E ×ˢ (univ : Finset F))
    (t:=(sweep (F:=F) c E) ×ˢ (periods (F:=F) c E)) code
  rw [←card_univ (α:=F),←card_product,←card_product]
  apply embed
  · rintro ⟨a,t⟩ hp
    have ha := (mem_product.mp hp).1
    have full : a+t • c∈sweep (F:=F) c E := mem_sweep.mpr ⟨a,ha,t,rfl⟩
    refine mem_product.mpr ⟨full,mem_filter.mpr ⟨mem_univ _,_,inside _ full,_,ha,?_⟩⟩
    change (t-rep (a+t • c)) • c=(a+t • c-rep (a+t • c) • c)-a
    rw [sub_smul]; abel
  · rintro ⟨a,t⟩ _ ⟨b,u⟩ _ h
    have e : a+t • c=b+u • c := congrArg Prod.fst h
    have e' : t-rep (a+t • c)=u-rep (b+u • c) := congrArg Prod.snd h
    rw [e] at e'
    have tu : t=u := by simpa only [sub_eq_sub_iff_add_eq_add,add_left_inj] using e'
    subst u
    exact Prod.ext (add_right_cancel e) rfl

def regions : List V → Finset V → List (Finset F)
  | [], _ => []
  | c::P, E => periods c E :: regions P (sweep (F:=F) c E)

def finish : List V → Finset V → Finset V
  | [], E => E
  | c::P, E => finish P (sweep (F:=F) c E)

def volume (P : List V) (E : Finset V) : ℕ :=
  ((regions (F:=F) P E).map Finset.card).prod

/-- The product of all scalar relative sizes is at least the ratio of the
initial observation volume to the final swept volume. -/
theorem volume_budget (P : List V) (E : Finset V) :
    E.card*Fintype.card F^P.length ≤ (finish (F:=F) P E).card*volume (F:=F) P E := by
  induction P generalizing E with
  | nil => simp [finish,volume,regions]
  | cons c P ih =>
    simp only [List.length_cons,pow_succ',finish,volume,regions,List.map_cons,List.prod_cons]
    calc
      _ = (E.card*Fintype.card F)*Fintype.card F^P.length := by ring
      _ ≤ ((sweep (F:=F) c E).card*(periods (F:=F) c E).card)*Fintype.card F^P.length :=
        Nat.mul_le_mul_right _ (volume_step c E)
      _ = ((sweep (F:=F) c E).card*Fintype.card F^P.length)*(periods (F:=F) c E).card := by ring
      _ ≤ ((finish (F:=F) P (sweep (F:=F) c E)).card*volume (F:=F) P (sweep (F:=F) c E))*
          (periods (F:=F) c E).card := Nat.mul_le_mul_right _ (ih _)
      _ = _ := by unfold volume; ring

private theorem volume_le (P : List V) (E : Finset V) : volume (F:=F) P E≤Fintype.card F^P.length := by
  induction P generalizing E with
  | nil => simp [volume,regions]
  | cons c P ih =>
    simpa [volume,regions,pow_succ'] using
      Nat.mul_le_mul (card_le_univ (periods (F:=F) c E)) (ih (sweep (F:=F) c E))

private theorem sweep_add {E K : Finset V} (h : ∀a∈E,∀b∈E,a+b∈K) (c : V) :
    ∀a∈sweep (F:=F) c E,∀b∈sweep (F:=F) c E,a+b∈sweep (F:=F) c K := by
  intro a ha b hb
  obtain ⟨x,hx,t,rfl⟩ := mem_sweep.mp ha
  obtain ⟨y,hy,s,rfl⟩ := mem_sweep.mp hb
  exact mem_sweep.mpr ⟨x+y,h _ hx _ hy,t+s,by rw [add_smul]; abel⟩

def doubleVolume (P : List V) (E : Finset V) : ℕ :=
  ((regions (F:=F) P E).map (fun S => (S+S).card)).prod

private theorem double_le {E K : Finset V} (h : ∀a∈E,∀b∈E,a+b∈K) (P : List V) :
    doubleVolume (F:=F) P E≤volume (F:=F) P K := by
  induction P generalizing E K with
  | nil => simp [doubleVolume,volume,regions]
  | cons c P ih =>
    simp only [doubleVolume,volume,regions,List.map_cons,List.prod_cons]
    apply Nat.mul_le_mul _ (ih (sweep_add h c))
    apply card_le_card
    intro s hs
    obtain ⟨t,ht,u,hu,rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨a,ha,b,hb,te⟩ := (mem_filter.mp ht).2
    obtain ⟨x,hx,y,hy,ue⟩ := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _,a+x,h _ ha _ hx,b+y,h _ hb _ hy,by
      rw [add_smul,te,ue]; abel⟩

/-- A common scale controls the product of the actual doubling constants of
all projected scalar period sets. The hypothesis is the volume budget at the
smallest scale, available from volume_budget. -/
theorem common_scale (P : List V) (E : ℕ→Finset V) {M K : ℕ} (hM : 0<M)
    (nested : ∀j<M, ∀a∈E j,∀b∈E j,a+b∈E (j+1))
    (budget : Fintype.card F^P.length ≤ K^M*volume (F:=F) P (E 0)) :
    ∃ j<M,doubleVolume (F:=F) P (E j) ≤ K*volume (F:=F) P (E j) := by
  by_contra! high
  have grow (j : ℕ) (hj : j<M) : K*volume (F:=F) P (E j)<volume (F:=F) P (E (j+1)) :=
    (high j hj).trans_le (double_le (nested j hj) P)
  have fast (j : ℕ) (hj : j<M) : K^(j+1)*volume (F:=F) P (E 0)<volume (F:=F) P (E (j+1)) := by
    induction j with
    | zero => simpa using grow 0 hj
    | succ j ih =>
      rw [pow_succ',Nat.mul_assoc]
      exact (Nat.mul_le_mul_left K (ih (by omega)).le).trans_lt (grow (j+1) hj)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  exact ((fast j (by omega)).trans_le (volume_le P _)).not_ge budget

omit [Fintype F] in
/-- Independent observation coordinates modulo the neutral directions contribute
their full product volume. For a coordinate box one can take any coordinate
basis of the quotient, so the exponent is the quotient dimension. -/
theorem box_volume {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module F W]
    (π : V→ₗ[F]W) (a : ι→V) (free : LinearIndependent F (fun i=>π (a i)))
    (B : Finset F) (K H : Finset V) (neutral : ∀h∈H,π h=0)
    (inside : ∀u : ι→F, (∀i,u i∈B) → ∑i,u i • a i∈K) :
    B.card^Fintype.card ι*H.card≤(K+H).card := by
  classical
  let words := Fintype.piFinset (fun _ : ι=>B)
  let value (u : ι→F) := ∑i,u i • a i
  have size : words.card=B.card^Fintype.card ι := by simp [words]
  rw [←size,←card_product]
  apply card_le_card_of_injOn (fun z : (ι→F)×V=>value z.1+z.2)
  · rintro ⟨u,h⟩ hp
    obtain ⟨hu,hh⟩ := mem_product.mp hp
    exact Finset.mem_add.mpr ⟨_,inside _ (Fintype.mem_piFinset.mp hu),_,hh,rfl⟩
  · rintro ⟨u,h⟩ ha ⟨v,k⟩ hb e
    change value u+h=value v+k at e
    have ee := congrArg π e
    simp only [map_add,neutral _ (mem_product.mp ha).2,neutral _ (mem_product.mp hb).2,add_zero,
      value,map_sum,map_smul] at ee
    have uv : u=v := funext (Fintype.linearIndependent_iffₛ.mp free u v ee)
    subst v
    exact Prod.ext rfl (add_left_cancel e)

/-- Translates by differences of window elements preserve a fixed fraction
of a positive observation at every point. -/
def Stable (E : Finset V) (κ : ℝ) (f : V→ℝ) : Prop :=
  ∀ x,∀ a∈E, ∀ b∈E,κ*f x≤f (x+(a-b))

private theorem stable_sweep {E : Finset V} {κ : ℝ} {f : V→ℝ} (h : Stable E κ f) (c : V) :
    Stable (sweep (F:=F) c E) κ (step (uniform F) c f) := by
  intro x a ha b hb
  obtain ⟨y,hy,t,rfl⟩ := mem_sweep.mp ha
  obtain ⟨z,hz,u,rfl⟩ := mem_sweep.mp hb
  rw [show x+(y+t • c-(z+u • c))=(x+(y-z))+(t-u) • c by rw [sub_smul]; abel,
    step_uniform]
  simp only [step,mul_sum]
  apply sum_le_sum
  intro s _
  rw [show x+(y-z)+s • c=(x+s • c)+(y-z) by abel,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _ _ hy _ hz) (by simp [uniform])

/-- Any collection of Haar coordinates can first be absorbed into the window,
including all coordinates outside the given tag. -/
theorem stable_finish (Q : List V) {E : Finset V} {κ : ℝ} {f : V→ℝ} (h : Stable E κ f) :
    Stable (finish (F:=F) Q E) κ (walk (uniform F) Q.reverse f) := by
  induction Q generalizing E f with
  | nil => simpa [finish,walk] using h
  | cons c Q ih =>
    simpa [finish,walk_append,walk] using ih (stable_sweep h c)

def onSet (B : Finset F) (t : F) : ℝ := if t∈B then (B.card:ℝ)⁻¹ else 0

private theorem scalar_stable {E : Finset V} (en : E.Nonempty) {κ : ℝ} {f : V→ℝ}
    (h : Stable E κ f) (c : V) (x : V) :
    κ*f x ≤ step (onSet (periods (F:=F) c E)) c f x := by
  let B := periods (F:=F) c E
  obtain ⟨y,hy⟩ := en
  have ne : B.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,y,hy,y,hy,by simp⟩⟩
  have pos : 0<(B.card:ℝ) := by exact_mod_cast ne.card_pos
  have point (t : F) (ht : t∈B) : κ*f x≤f (x+t • c) := by
    obtain ⟨a,ha,b,hb,eq⟩ := (mem_filter.mp ht).2
    rw [eq]; exact h _ _ ha _ hb
  have total := sum_le_sum (s:=B) (fun t ht=>point t ht)
  simp only [sum_const,nsmul_eq_mul] at total
  change _≤∑t,onSet B t*f (x+t • c)
  simp only [onSet,ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter,←mul_sum]
  exact (le_inv_mul_iff₀ pos).mpr total

/-- A product gain yields a gain on one of the specific scalar period sets
whose collective volume and doubling are bounded above. Arbitrary per-region
gain thresholds are allowed. -/
theorem source (w : F→ℝ) (wn : ∀t,0≤w t) (P : List V) (E : Finset V) (en : E.Nonempty)
    (f : V→ℝ) (fnn : ∀x,0≤f x) {κ : ℝ} (kp : 0<κ) (st : Stable E κ f)
    (G : Finset F→ℝ) (gn : ∀B,0≤G B) (x : V)
    (gain : ((regions (F:=F) P E).map G).prod*walk (uniform F) P.reverse f x <
      walk w P.reverse f x) :
    ∃ B∈regions (F:=F) P E, ∃ z : F,κ*G B*uniform F z < convolve w (onSet B) z := by
  classical
  by_contra! small
  suffices bd : ∀ (P : List V) (E : Finset V) (f : V→ℝ), E.Nonempty → (∀x,0≤f x) →
      Stable E κ f → (∀ B∈regions (F:=F) P E, ∀z,convolve w (onSet B) z≤κ*G B*uniform F z) →
      ∀x,walk w P.reverse f x≤((regions (F:=F) P E).map G).prod*walk (uniform F) P.reverse f x from
    gain.not_ge (bd P E f en fnn st small x)
  intro L
  induction L with
  | nil => simp [regions,walk]
  | cons c L ih =>
    intro E f en fnn st small x
    let B := periods (F:=F) c E
    have one (z : V) : step w c f z≤G B*step (uniform F) c f z := by
      by_contra! high
      obtain ⟨a,e⟩ := homogeneous w (onSet B) wn c f fnn kp (scalar_stable en st c) z high
      exact e.not_ge (small B List.mem_cons_self a)
    have first := walk_mono w wn L.reverse (show step w c f≤(fun z=>G B*step (uniform F) c f z) from one) x
    rw [walk_scale] at first
    obtain ⟨y,hy⟩ := en
    have sn : (sweep (F:=F) c E).Nonempty := ⟨y,mem_sweep.mpr ⟨y,hy,0,by simp⟩⟩
    have fn (z : V) : 0 ≤ step (uniform F) c f z := sum_nonneg (fun t _=>
      mul_nonneg (by simp [uniform]) (fnn _))
    have rest := ih (sweep (F:=F) c E) (step (uniform F) c f) sn fn (stable_sweep st c)
      (fun S hs=>small S (List.mem_cons_of_mem _ hs)) x
    simp only [List.reverse_cons,walk_append,walk,regions,List.map_cons,List.prod_cons]
    exact first.trans ((mul_le_mul_of_nonneg_left rest (gn B)).trans_eq (mul_assoc ..).symm)

section Interval
variable {p : ℕ} [Fact p.Prime]

/-- Taking least nonnegative integer representatives costs a factor of two
in the size of a sumset, since an integer pair-sum wraps at most once. -/
private theorem lift_double (T : Finset (ZMod p)) :
    (T.image ZMod.val+T.image ZMod.val).card≤2*(T+T).card := by
  rw [←card_range 2,←card_product]
  apply card_le_card_of_injOn (fun n : ℕ=>(n/p,(n:ZMod p)))
  · intro n hn
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    apply mem_product.mpr
    constructor
    · have ex : x.val<p := x.val_lt
      have ey := y.val_lt
      apply mem_range.mpr ((Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr _)
      omega
    · simpa only [Nat.cast_add,ZMod.natCast_zmod_val] using add_mem_add hx hy
  · intro a _ b _ eq
    have d : a/p=b/p := congrArg Prod.fst eq
    have m := congrArg (fun z : ℕ×ZMod p=>z.2.val) eq
    change (a:ZMod p).val=(b:ZMod p).val at m
    simp only [ZMod.val_natCast] at m
    exact (Nat.div_add_mod a p).symm.trans ((by rw [d,m] : p*(a/p)+a%p=p*(b/p)+b%p).trans
      (Nat.div_add_mod b p))

/-- A genuine integer-cap bound for every scalar translate detected by
the quotient period theorem. -/
theorem localized {k : ℕ} (hk : 3≤k) (A B : Finset (ZMod p))
    (free : Erdos142General.APFree k (A.image ZMod.val)) (z : ZMod p) :
    (A.filter (fun x=>z-x∈B)).card≤2*Erdos142General.r k (64*(B+B).card) := by
  let T := B.image (fun b=>z-b)
  have big : (T+T).card≤(B+B).card := by
    apply le_trans (b:=((B+B).image (fun t=>z+z-t)).card) _ card_image_le
    apply card_le_card
    intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨a+b,add_mem_add ha hb,by abel⟩
  let U := A.filter (fun x=>z-x∈B)
  have sub : U.image ZMod.val ⊆ A.image ZMod.val ∩ T.image ZMod.val := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_image.mpr ⟨x,ha,rfl⟩,mem_image.mpr
      ⟨x,mem_image.mpr ⟨z-x,hb,by abel⟩,rfl⟩⟩
  have bound := Erdos142SumsetModel.localized hk (A.image ZMod.val) (T.image ZMod.val) free
  have size := (lift_double T).trans (Nat.mul_le_mul_left 2 big)
  have cut : 32*(T.image ZMod.val+T.image ZMod.val).card≤64*(B+B).card := by omega
  calc
    _ = (U.image ZMod.val).card := (card_image_of_injective _ (ZMod.val_injective p)).symm
    _ ≤ _ := (card_le_card sub).trans (bound.trans (Nat.mul_le_mul_left 2 (Erdos142General.r_mono k cut)))

theorem onSet_convolve (A B : Finset (ZMod p)) (z : ZMod p) :
    convolve (onSet A) (onSet B) z=((A.filter (fun x=>z-x∈B)).card:ℝ)*
      (A.card:ℝ)⁻¹*(B.card:ℝ)⁻¹ := by
  classical
  unfold convolve onSet
  simp only [ite_mul,zero_mul,mul_ite,mul_zero,←sum_filter,filter_mem_eq_inter,
    sum_const,nsmul_eq_mul]
  rw [show ((univ.filter fun a=>z-a∈B)∩A)=A.filter (fun a=>z-a∈B) by ext a; simp [and_comm]]
  ring

/-- A product gain witnesses the indicated unconditional numerical inequality
for the original integer progression extremum and a projected sumset. -/
theorem source_extremum {k : ℕ} (hk : 3≤k) (A : Finset (ZMod p)) (an : A.Nonempty)
    (free : Erdos142General.APFree k (A.image ZMod.val))
    {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (P : List W) (E : Finset W) (en : E.Nonempty) (f : W→ℝ) (fnn : ∀x,0≤f x)
    {κ : ℝ} (kp : 0<κ) (st : Stable E κ f) (G : Finset (ZMod p)→ℝ) (gn : ∀B,0≤G B) (x : W)
    (gain : ((regions (F:=ZMod p) P E).map G).prod*walk (uniform (ZMod p)) P.reverse f x <
      walk (onSet A) P.reverse f x) :
    ∃ B∈regions (F:=ZMod p) P E, κ*G B*A.card*B.card <
      2*p*(Erdos142General.r k (64*(B+B).card):ℝ) := by
  obtain ⟨B,hB,z,hi⟩ := source (onSet A) (fun t=>by by_cases h : t∈A <;> simp [onSet,h])
    P E en f fnn kp st G gn x gain
  have bn : B.Nonempty := by
    by_contra! empty
    rw [onSet_convolve,empty] at hi
    simp at hi
    exact hi.not_ge (mul_nonneg (mul_nonneg kp.le (gn _)) (by simp [uniform]))
  have ap : 0<(A.card:ℝ) := by exact_mod_cast an.card_pos
  have bp : 0<(B.card:ℝ) := by exact_mod_cast bn.card_pos
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [onSet_convolve] at hi
  simp only [uniform,ZMod.card] at hi
  field_simp at hi
  have bound : ((A.filter (fun t=>z-t∈B)).card:ℝ)≤2*Erdos142General.r k (64*(B+B).card) := by
    exact_mod_cast localized hk A B free z
  exact ⟨B,hB,by nlinarith only [hi,mul_le_mul_of_nonneg_left bound pp.le]⟩

end Interval
end Erdos142QuotientPeriods
