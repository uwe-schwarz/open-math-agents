import Erdos142DirectionLimit

/-! Large sets whose nontrivial arithmetic progressions use only short steps. -/
namespace Erdos142DirectionSupport
open Finset Filter Real Erdos142General Erdos142DirectionLimit
open scoped Topology Classical

/-- Nontrivial k-term progressions, specified by their initial term and positive step. -/
def progressions (k N : ℕ) (A : Finset ℕ) : Finset (ℕ×ℕ) :=
  (range N ×ˢ range N).filter fun p => 0<p.2 ∧ ∀j∈range k, p.1+j*p.2∈A

/-- The differences occurring in those progressions. -/
def support (k N : ℕ) (A : Finset ℕ) := (progressions k N A).image Prod.snd

/-- Inflate the sites of a cap to t consecutive sites with stride 2t.
Every internal progression then has step strictly below t. -/
theorem inflate {k : ℕ} (hk : 0<k) (m t : ℕ) (ht : 0<t) :
    ∃ A⊆range (2*m*t), A.card=t*r k m ∧
      ∀ a d : ℕ, (∀ j<k, a+j*d∈A) → d<t := by
  classical
  obtain ⟨B,sub,free,sz⟩ := r_spec hk m
  let code (p : ℕ×ℕ) := 2*t*p.1+p.2
  let A := (B ×ˢ range t).image code
  have decode {p : ℕ×ℕ} (h : p∈B ×ˢ range t) :
      code p/(2*t)=p.1 ∧ code p%(2*t)=p.2 := by
    have low := mem_range.mp (mem_product.mp h).2
    have bd : p.2<2*t := by omega
    simp [code,Nat.mul_add_div (by omega : 0<2*t),Nat.div_eq_of_lt bd,Nat.mod_eq_of_lt bd]
  refine ⟨A,?_,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    have h₁ := mem_range.mp (sub (mem_product.mp hp).1)
    have h₂ := mem_range.mp (mem_product.mp hp).2
    have le := Nat.mul_le_mul_left (2*t) (show p.1+1 ≤ m from h₁)
    rw [Nat.mul_add_one] at le
    exact mem_range.mpr (show 2*t*p.1+p.2<2*m*t by nlinarith only [le,h₂,ht])
  · have inject : Set.InjOn code (↑(B ×ˢ range t)) := by
      intro p hp q hq e
      exact Prod.ext ((decode hp).1.symm.trans ((congrArg (·/(2*t)) e).trans (decode hq).1))
        ((decode hp).2.symm.trans ((congrArg (·%(2*t)) e).trans (decode hq).2))
    simp [A,card_image_of_injOn inject,sz,Nat.mul_comm]
  · intro a d hit
    let b j := (a+j*d)/(2*t)
    let c j := (a+j*d)%(2*t)
    let e := (d+t)/(2*t)
    have parts (j : ℕ) (hj : j<k) : b j∈B ∧ c j<t := by
      obtain ⟨p,hp,eqn⟩ := mem_image.mp (hit j hj)
      have signs := decode hp
      rw [eqn] at signs
      change b j=p.1 ∧ c j=p.2 at signs
      rw [signs.1,signs.2]
      exact ⟨(mem_product.mp hp).1,mem_range.mp (mem_product.mp hp).2⟩
    have original (j : ℕ) : 2*t*b j+c j=a+j*d := Nat.div_add_mod _ _
    have step (j : ℕ) (hj : j+1<k) : b j+e=b (j+1) := by
      have z := original j
      have y := original (j+1)
      rw [Nat.succ_mul j d] at y
      have l := (parts j (by omega)).2
      have u := (parts (j+1) hj).2
      have merged : 2*t*b j+(d+t)=2*t*b (j+1)+(c (j+1)+t-c j) := by omega
      have q := congrArg (·/(2*t)) merged
      simpa only [Nat.mul_add_div (by omega : 0<2*t),Nat.div_eq_of_lt (show c (j+1)+t-c j<2*t by omega),Nat.add_zero] using q
    have all (j : ℕ) (hj : j<k) : b 0+j*e=b j := by
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.succ_mul,←Nat.add_assoc,ih (by omega),step j hj]
    have zero := free (b 0) e (fun j hj => (all j hj).symm ▸ (parts j hj).1)
    have little := Nat.div_eq_zero_iff.mp zero
    omega

private lemma counts {A : Finset ℕ} {k N t : ℕ}
    (small : ∀a d : ℕ, (∀j<k, a+j*d∈A) → d<t) :
    (support k N A).card≤t ∧ (progressions k N A).card≤N*t := by
  have site {p} (hp : p∈progressions k N A) : p.1<N ∧ p.2<t := by
    obtain ⟨fit,_,terms⟩ := mem_filter.mp hp
    exact ⟨mem_range.mp (mem_product.mp fit).1,small _ _ (fun _ h => terms _ (mem_range.mpr h))⟩
  constructor
  · have sub : support k N A⊆range t := by
      intro d hd
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
      exact mem_range.mpr (site hp).2
    simpa only [card_range] using card_le_card sub
  · have sub : progressions k N A⊆range N ×ˢ range t := fun _ h =>
      mem_product.mpr ⟨mem_range.mpr (site h).1,mem_range.mpr (site h).2⟩
    simpa only [card_product,card_range] using card_le_card sub

private lemma usable {ζ : ℝ} (hz : 0<ζ) : ∀ᶠ N : ℕ in atTop,
    0<budget ζ N ∧ 2*budget ζ N≤N := by
  have top := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [budget_laws hz,top.eventually_ge_atTop 1] with N laws large
  change 1≤log (N:ℝ) at large
  refine ⟨laws.1,?_⟩
  have one : 1≤width ζ (log N) := mul_one (1:ℝ) ▸ mul_le_mul
    (one_le_rpow large (by norm_num : (0:ℝ)≤5/6))
    (one_le_rpow (by linarith only [log_nonneg large] : 1≤1+log (log N)) (by linarith : (0:ℝ)≤1/6+ζ))
    (by norm_num) (by positivity)
  have big : log 2≤width ζ (log N) := by linarith only [one,Real.log_two_lt_d9]
  have expb := Real.exp_le_exp.mpr (neg_le_neg big)
  rw [Real.exp_neg (log 2),exp_log (by norm_num)] at expb
  have floorbd : (budget ζ N:ℝ)≤(N:ℝ)*exp (-width ζ (log N)) := Nat.floor_le (by positivity)
  exact_mod_cast (by linarith only [floorbd,mul_le_mul_of_nonneg_left expb (Nat.cast_nonneg (α:=ℝ) N)] :
    2*(budget ζ N:ℝ)≤N)

private lemma selected_scales {ζ : ℝ} (hz : 0<ζ) : ∃ N : ℕ→ℕ, StrictMono N ∧ ∀j,
    4*(j+1)*budget ζ (N j)*r 3 (N j)<N j*r 3 (budget ζ (N j)) ∧
    0<budget ζ (N j) ∧ 2*budget ζ (N j)≤N j := by
  classical
  have choices (j limit : ℕ) := frequently_atTop.mp
    ((density_jump hz (4*(j+1)) (by omega)).and_eventually (usable hz)) limit
  choose pick large spec using choices
  let N : ℕ→ℕ := Nat.rec (motive:=fun _ => ℕ) (pick 0 0) (fun i prev => pick (i+1) (prev+1))
  have mono : StrictMono N := strictMono_nat_of_lt_succ (fun i => large (i+1) (N i+1))
  refine ⟨N,mono,?_⟩
  intro j
  cases j with
  | zero => exact spec 0 0
  | succ j => exact spec (j+1) (N j+1)

/-- An increasing sequence of substantially oversized sets whose entire AP
support lies below the explicit logarithmically corrected threshold. -/
theorem concentrated_subsequence {ζ : ℝ} (hz : 0<ζ) :
    ∃ N : ℕ→ℕ, ∃ A : ℕ→Finset ℕ, ∃ t : ℕ→ℕ, StrictMono N ∧ ∀ j : ℕ,
      A j⊆range (N j) ∧ j*r 3 (N j)<(A j).card ∧
      (∀a d : ℕ, (∀l<3, a+l*d∈A j) → d<t j) ∧
      (t j:ℝ)≤exp (width ζ (log (N j))) ∧
      (support 3 (N j) (A j)).card≤t j ∧ (progressions 3 (N j) (A j)).card≤N j*t j := by
  classical
  obtain ⟨N,mono,scales⟩ := selected_scales hz
  let m j := budget ζ (N j)
  let t j := N j/(2*m j)
  have selected (j : ℕ) : 4*(j+1)*m j*r 3 (N j)<N j*r 3 (m j) ∧ 0 < m j ∧ 2*m j≤N j := scales j
  have pos (j : ℕ) : 0<t j := Nat.div_pos (selected j).2.2 (by have := (selected j).2.1; omega)
  choose A sub size diff using fun j => inflate (by decide : 0<3) (m j) (t j) (pos j)
  refine ⟨N,A,t,mono,?_⟩
  intro j
  have span : 2*m j*t j≤N j := Nat.mul_div_le _ _
  have s := selected j
  have denom : 0<2*m j := by omega
  have almost := Nat.lt_mul_div_succ (N j) denom
  change N j<2*m j*(t j+1) at almost
  have fit : N j≤4*m j*t j := by nlinarith only [almost,Nat.mul_le_mul_left (2*m j) (pos j)]
  refine ⟨(sub j).trans (range_mono span),?_,diff j,?_,counts (diff j)⟩
  · rw [size j]
    apply lt_of_mul_lt_mul_left (a:=4*m j) _ (Nat.zero_le _)
    nlinarith only [s.1,Nat.mul_le_mul_right (r 3 (m j)) fit,Nat.zero_le (m j*r 3 (N j))]
  · let nr : ℝ := Nat.cast (N j)
    let mr : ℝ := Nat.cast (m j)
    let tr : ℝ := Nat.cast (t j)
    let G := width ζ (log nr)
    have ev := Nat.lt_floor_add_one (nr*exp (-G))
    change nr*exp (-G) < mr+1 at ev
    have mp : 1 ≤ mr := by dsimp [mr]; exact_mod_cast s.2.1
    rw [exp_neg,←div_eq_mul_inv] at ev
    have up := (div_lt_iff₀ (exp_pos G)).mp (ev.trans_le (by linarith only [mp] : mr+1≤2*mr))
    have cast : 2*mr*tr≤nr := by dsimp [mr,tr,nr]; exact_mod_cast span
    exact le_of_mul_le_mul_left (a:=2*mr) (cast.trans up.le) (by linarith only [mp])

/-- Along one sequence the number of distinct differences is at most
N^ε and the number of nontrivial progressions is at most N^(1+ε),
eventually for every ε>0, while the ratio of set size to r₃ diverges. -/
theorem subpolynomial_support : ∃ N : ℕ→ℕ, ∃ A : ℕ→Finset ℕ, StrictMono N ∧
    (∀j, A j⊆range (N j) ∧ j*r 3 (N j)<(A j).card) ∧
    ∀ ε : ℝ, 0<ε → ∀ᶠ j : ℕ in atTop,
      ((support 3 (N j) (A j)).card:ℝ)≤(N j:ℝ)^ε ∧
      ((progressions 3 (N j) (A j)).card:ℝ)≤(N j:ℝ)^(1+ε) := by
  obtain ⟨N,A,t,mono,spec⟩ := concentrated_subsequence (by norm_num : (0:ℝ)<1)
  refine ⟨N,A,mono,fun j => ⟨(spec j).1,(spec j).2.1⟩,?_⟩
  intro ε he
  have ntop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp mono.tendsto_atTop
  have ltop := tendsto_log_atTop.comp ntop
  filter_upwards [ltop.eventually (width_le (by norm_num : (0:ℝ)<1) he),ntop.eventually_gt_atTop 0] with j short hp
  change 0<(N j:ℝ) at hp
  have sp := spec j
  have e := Real.exp_le_exp.mpr short
  change exp (width 1 (log (N j)))≤exp (ε*log (N j)) at e
  rw [mul_comm ε (log (N j)),←rpow_def_of_pos hp] at e
  have tbd := sp.2.2.2.1.trans e
  refine ⟨(show ((support 3 (N j) (A j)).card:ℝ)≤t j by exact_mod_cast sp.2.2.2.2.1).trans tbd,?_⟩
  have c : ((progressions 3 (N j) (A j)).card:ℝ)≤(N j:ℝ)*t j := by exact_mod_cast sp.2.2.2.2.2
  rw [rpow_add hp,rpow_one]
  exact c.trans (mul_le_mul_of_nonneg_left tbd hp.le)

/-- One can first prescribe a list of differences to exclude. An oversized
set avoiding this list then still has at most N/budget distinct AP steps
and at most |A| N/budget nontrivial progressions. -/
theorem prescreened_subsequence {ζ : ℝ} (hz : 0<ζ) : ∃ N : ℕ→ℕ, StrictMono N ∧
    ∀j, ∀D : Finset ℕ, D.card≤budget ζ (N j) → ∃ A⊆range (N j),
      Erdos142DirectionTests.FreeAt 3 D A ∧ j*r 3 (N j)<A.card ∧
      budget ζ (N j)*(support 3 (N j) A).card≤N j ∧
      budget ζ (N j)*(progressions 3 (N j) A).card≤A.card*N j := by
  obtain ⟨N,mono,scales⟩ := selected_scales hz
  refine ⟨N,mono,?_⟩
  intro j D size
  let m := budget ζ (N j)
  have data := scales j
  obtain ⟨A,sub,T,free,high,few,all⟩ := Erdos142DirectionTests.avoid_steps_sparse
    (by decide : 3≤3) data.2.1 D size (N j)
  have covered {p} (hp : p∈progressions 3 (N j) A) : p.1∈A ∧ p.2∈T := by
    obtain ⟨_,dp,hits⟩ := mem_filter.mp hp
    have h (i : ℕ) (hi : i<3) := hits i (mem_range.mpr hi)
    exact ⟨by simpa using h 0 (by decide),all _ _ dp.ne' h⟩
  have st : support 3 (N j) A⊆T := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    exact (covered hp).2
  have block : progressions 3 (N j) A⊆A ×ˢ T := fun _ h => mem_product.mpr (covered h)
  have triples := card_le_card block
  rw [card_product] at triples
  refine ⟨A,sub,free,?_,(Nat.mul_le_mul_left _ (card_le_card st)).trans few,?_⟩
  · change 4*(j+1)*m*r 3 (N j)<N j*r 3 m ∧ _ at data
    change N j*r 3 m≤4*m*A.card at high
    apply lt_of_mul_lt_mul_left (a:=4*m) _ (Nat.zero_le _)
    nlinarith only [data.1,high,Nat.zero_le (m*r 3 (N j))]
  · calc _ ≤ m*(A.card*T.card) := Nat.mul_le_mul_left _ triples
         _ = A.card*(m*T.card) := by ring
         _ ≤ _ := Nat.mul_le_mul_left A.card few

open Erdos142DirectionTests

/-- For any finitely supported distribution on query lists, a single large
set has detection probability at most the mean list length divided by 2m.
The weights need not be normalized. -/
theorem randomized_lists {ι : Type*} {k m : ℕ} (hk : 3≤k) (hm : 0 < m) (N : ℕ)
    (I : Finset ι) (D : ι→Finset ℕ) (w : ι→ℝ) (hw : ∀i∈I,0≤w i) :
    ∃ A⊆range N, N*r k m≤4*m*A.card ∧
      (2*(m:ℝ))*(∑i∈I with ¬FreeAt k (D i) A, w i) ≤ ∑i∈I, w i*(D i).card := by
  classical
  obtain ⟨P,hp,F,fit,thin⟩ := hard_distribution hk hm N
  let hit (i : ι) (u : Fin P) := ¬FreeAt k (D i) (F u)
  let bucket (i : ι) := (univ : Finset (Fin P)).filter (hit i)
  let tests (d : ℕ) := (univ : Finset (Fin P)).filter (fun u => ¬FreeAt k {d} (F u))
  have subset (i : ι) : bucket i⊆(D i).biUnion tests := by
    intro u hu
    have no := (mem_filter.mp hu).2
    change ¬FreeAt k (D i) (F u) at no
    unfold FreeAt at no
    push Not at no
    obtain ⟨a,d,hd,terms,ne⟩ := no
    exact mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨mem_univ _,fun good => ne (good a d (mem_singleton_self _) terms)⟩⟩
  have per (i : ι) : 2*m*(bucket i).card≤(D i).card*P := calc
    _ ≤ 2*m*(∑d∈D i, (tests d).card) := Nat.mul_le_mul_left _ ((card_le_card (subset i)).trans card_biUnion_le)
    _ = ∑d∈D i, 2*m*(tests d).card := by rw [mul_sum]
    _ ≤ ∑_d∈D i,P := sum_le_sum (fun d _ => thin d)
    _ = _ := by simp
  let fail (u : Fin P) := ∑i∈I, if hit i u then w i else 0
  have summed : (∑u : Fin P, (2*(m:ℝ))*fail u) ≤ (P:ℝ)*∑i∈I,w i*(D i).card := calc
    _ = ∑i∈I, ∑u : Fin P, (2*(m:ℝ))*(if hit i u then w i else 0) := by simp only [fail,mul_sum]; rw [sum_comm]
    _ = ∑i∈I, w i*(2*(m:ℝ)*(bucket i).card) := by
      apply sum_congr rfl
      intro i _
      rw [←mul_sum]
      have eq : (∑u : Fin P, if hit i u then w i else 0)=((bucket i).card:ℝ)*w i := by
        rw [←sum_filter]
        simp [bucket]
      rw [eq]; ring
    _ ≤ ∑i∈I,w i*((D i).card*(P:ℝ)) := sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast per i) (hw i hi))
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  let _ : NeZero P := ⟨hp.ne'⟩
  obtain ⟨u,_,best⟩ := (univ : Finset (Fin P)).exists_min_image fail univ_nonempty
  refine ⟨F u,(fit u).1,(fit u).2,?_⟩
  have cost : (P:ℝ)*((2*(m:ℝ))*fail u)≤(P:ℝ)*∑i∈I,w i*(D i).card := calc
    _ = ∑_v : Fin P, (2*(m:ℝ))*fail u := by simp
    _ ≤ ∑v : Fin P, (2*(m:ℝ))*fail v := sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left (best v hv) (by positivity))
    _ ≤ _ := summed
  rw [sum_filter]
  exact le_of_mul_le_mul_left cost (by exact_mod_cast hp)

/-- The scale sequence is independent of the query distribution. Even
nonuniform randomized direction tests have a single large adversarial set
with detection probability bounded by their expected all-negative list length. -/
theorem randomized_subsequence {ζ : ℝ} (hz : 0<ζ) : ∃ N : ℕ→ℕ, StrictMono N ∧
    ∀ j, ∀ (ι : Type) (I : Finset ι) (D : ι→Finset ℕ) (w : ι→ℝ), (∀i∈I,0≤w i) →
      ∃ A⊆range (N j), j*r 3 (N j)<A.card ∧
        (2*(budget ζ (N j):ℝ))*(∑i∈I with ¬FreeAt 3 (D i) A,w i)≤∑i∈I,w i*(D i).card := by
  obtain ⟨N,mono,scales⟩ := selected_scales hz
  refine ⟨N,mono,?_⟩
  intro j ι I D w hw
  obtain ⟨A,fit,high,low⟩ := randomized_lists (by decide : 3≤3) (scales j).2.1 (N j) I D w hw
  refine ⟨A,fit,?_,low⟩
  apply lt_of_mul_lt_mul_left (a:=4*budget ζ (N j)) _ (Nat.zero_le _)
  nlinarith only [(scales j).1,high,Nat.zero_le (budget ζ (N j)*r 3 (N j))]

end Erdos142DirectionSupport
