import Erdos142SiftIncrement

/-! Localizing a large autocorrelation on a narrower translate and iterating the gain. -/

noncomputable section
namespace Erdos142EnergyPump
open Finset Erdos142Sifting Erdos142SiftIncrement
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def pairMean (A Y Z : Finset G) : ℝ :=
  pairs Y Z (fun d => (diffCount A d:ℝ)) / ((Y.card:ℝ)*Z.card)

def window (C V : Finset G) (y : G) := C.filter (fun z => z-y∈V)

theorem window_subset (C V : Finset G) (y : G) :
    window C V y ⊆ V.image (fun v=>v+y) := by
  intro z hz
  exact mem_image.mpr ⟨z-y,(mem_filter.mp hz).2,sub_add_cancel ..⟩

theorem cover_sum (C V T : Finset G) (cover : ∀z∈C,∀v∈V,z-v∈T) (f : G→ℝ) :
    (∑ y∈T, ∑ z∈window C V y, f z) = (V.card:ℝ)*∑ z∈C,f z := by
  simp only [window,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro z hz
  have h : T.filter (fun y=>z-y∈V) = V.image (fun v=>z-v) := by
    ext y
    constructor
    · intro hy
      exact mem_image.mpr ⟨z-y,(mem_filter.mp hy).2,by simp⟩
    · intro hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨cover z hz v hv,by simpa using hv⟩
  rw [←sum_filter,h,sum_const,card_image_of_injective _ sub_right_injective,nsmul_eq_mul]

theorem cover_pairs (C V T : Finset G) (cover : ∀z∈C,∀v∈V,z-v∈T) (f : G→ℝ) :
    (∑ y∈T,pairs C (window C V y) f)=(V.card:ℝ)*pairs C C f := by
  simp only [pairs,sum_product]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun x _ => cover_sum C V T cover (fun z=>f (x-z))

theorem nonneg_pairMean (A Y Z : Finset G) : 0≤pairMean A Y Z := by
  unfold pairMean pairs
  positivity

theorem pairMean_le (A Y Z : Finset G) : pairMean A Y Z ≤ A.card := by
  unfold pairMean
  apply div_le_of_le_mul₀ (by positivity) (Nat.cast_nonneg _)
  unfold pairs
  calc
    _ ≤ ∑ _w∈Y ×ˢ Z,(A.card:ℝ) := sum_le_sum fun _ _ =>
      Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    _ = _ := by simp; ring

theorem pairMean_mul (A Y Z : Finset G) :
    pairMean A Y Z*((Y.card:ℝ)*Z.card) = pairs Y Z (fun d => (diffCount A d:ℝ)) := by
  by_cases hy : Y.Nonempty
  · by_cases hz : Z.Nonempty
    · exact div_mul_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr hy.card_pos.ne')
          (Nat.cast_ne_zero.mpr hz.card_pos.ne'))
    · simp [not_nonempty_iff_eq_empty.mp hz,pairs]
  · simp [not_nonempty_iff_eq_empty.mp hy,pairs]

/-- A large self-average on C survives in a pair whose second factor is localized
to one translate of V. A small window contributes at most its size times the
pointwise autocorrelation bound. This gives linear, multiplicative density loss. -/
theorem narrow (A C U V T : Finset G) (hC : C.Nonempty) (hV : V.Nonempty)
    (cover : ∀z∈C,∀v∈V,z-v∈T) (outer : (T.card:ℝ)≤2*U.card)
    {α γ σ : ℝ} (ha : 0<α) (hg : 0<γ) (hs : 0<σ) (density : γ*U.card≤C.card)
    (floor' : α*A.card≤σ) (high : 5*σ≤pairMean A C C) :
    ∃y∈T, α*γ*V.card≤(window C V y).card ∧ 2*σ≤pairMean A C (window C V y) := by
  classical
  by_contra! hn
  let E (y : G) := window C V y
  have each (y : G) (hy : y∈T) :
      pairs C (E y) (fun d => (diffCount A d:ℝ)) ≤
        (2*σ*C.card)*(E y).card + (α*γ*V.card)*(C.card*A.card) := by
    rw [←pairMean_mul]
    by_cases good : α*γ*V.card≤((E y).card:ℝ)
    · have h := mul_le_mul_of_nonneg_right (hn y hy good).le
          (by positivity : 0≤(C.card:ℝ)*(E y).card)
      nlinarith only [h,show 0≤(α*γ*(V.card:ℝ))*(C.card*A.card) by positivity]
    · exact le_trans (mul_le_mul_of_nonneg_right (pairMean_le ..) (by positivity)) (by
        have h := mul_le_mul_of_nonneg_right (le_of_not_ge good) (by positivity : 0≤(C.card:ℝ)*A.card)
        nlinarith only [h,show 0≤2*σ*C.card*(E y).card by positivity])
  have total := sum_le_sum each
  have cm := cover_sum C V T cover (fun _=> (1:ℝ))
  simp only [sum_const, nsmul_eq_mul,mul_one] at cm
  change (∑ y∈T,((E y).card:ℝ))=_ at cm
  rw [cover_pairs C V T cover] at total
  rw [sum_add_distrib,←mul_sum,cm,sum_const,nsmul_eq_mul,←pairMean_mul] at total
  have h1 : (T.card:ℝ)*(γ*α*(A.card:ℝ)) ≤ (2*C.card)*σ := calc
    _ ≤ (2*(U.card:ℝ))*(γ*(α*A.card)) := by rw [←mul_assoc γ]; gcongr
    _ = (2*(γ*U.card))*(α*A.card) := by ring
    _ ≤ (2*(C.card:ℝ))*σ := by gcongr
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0≤(V.card:ℝ)*C.card by positivity)
  have h3 := mul_le_mul_of_nonneg_right high (show 0≤(V.card:ℝ)*C.card*C.card by positivity)
  have hc : 0<(C.card:ℝ) := by exact_mod_cast hC.card_pos
  have hv : 0<(V.card:ℝ) := by exact_mod_cast hV.card_pos
  nlinarith only [total,h2,h3,show 0<σ*(V.card:ℝ)*C.card*C.card by positivity]

/-- A family of two nested window sizes at successive stages. Both containers
may have arbitrary centers; the next large container can be either old one. -/
def CanRefine (Boxes : ℕ → Finset G → Finset G → Prop) : Prop :=
  ∀ n U V, Boxes n U V → ∀ W, W=U ∨ W=V →
    Boxes (n+1) W W ∨ ∃ V' T : Finset G, V'.Nonempty ∧
      (∀z∈W,∀v∈V',z-v∈T) ∧ (T.card:ℝ)≤2*W.card ∧
      ∀y∈T,Boxes (n+1) W (V'.image (fun v=>v+y))

def exponentCost (h : ℕ) : ℕ := 1025*h+2

omit [AddCommGroup G] [DecidableEq G] in
private theorem size_after {h e : ℕ} {W C Y : Finset G} {a σ : ℝ}
    (ha : 0<a) (floor' : (1/2:ℝ)^h*a≤σ)
    (hC : (1/2:ℝ)^e*W.card≤C.card)
    (hs : (C.card:ℝ)*(σ/a)^1024/4≤Y.card) :
    (1/2:ℝ)^(e+1024*h+2)*W.card≤Y.card := by
  have base := (le_div_iff₀ ha).mpr floor'
  have hh := pow_le_pow_left₀ (by positivity : 0≤(1/2:ℝ)^h) base 1024
  calc
    _ = ((1/2:ℝ)^e*W.card)*((1/2:ℝ)^h)^1024/4 := by
      rw [pow_add,pow_add,Nat.mul_comm 1024 h,pow_mul]
      ring
    _ ≤ (C.card:ℝ)*(σ/a)^1024/4 := by gcongr
    _ ≤ _ := hs

private theorem stage_bound {h n : ℕ} {a σ : ℝ} (ha : 0<a)
    (h0 : (1/2:ℝ)^h*a≤σ) (h1 : (2:ℝ)^n*σ≤a) : n≤h := by
  have h2 : (2:ℝ)^n*((1/2:ℝ)^h*a) ≤ a := (mul_le_mul_of_nonneg_left h0 (by positivity)).trans h1
  have th : (1/2:ℝ)^h*(2:ℝ)^h=1 := by rw [←mul_pow]; norm_num
  have u := mul_le_mul_of_nonneg_right h2 (show 0≤(2:ℝ)^h by positivity)
  have v : (2:ℝ)^n*a ≤ (2:ℝ)^h*a := by
    calc
      _ = ((2:ℝ)^n*((1/2:ℝ)^h*a))*2^h := by rw [show (2:ℝ)^n*((1/2:ℝ)^h*a)*2^h=2^n*a*((1/2:ℝ)^h*2^h) by ring,th,mul_one]
      _ ≤ a*2^h := u
      _ = _ := mul_comm .. 
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp ((mul_le_mul_iff_left₀ ha).mp v)

structure Candidate (A : Finset G) (Boxes : ℕ→Finset G→Finset G→Prop)
    (h j : ℕ) (σ₀ : ℝ) (n : ℕ) where
  U : Finset G
  V : Finset G
  C : Finset G
  D : Finset G
  boxes : Boxes n U V
  csub : C⊆U
  dsub : D⊆V
  cne : C.Nonempty
  dne : D.Nonempty
  lowerC : (1/2:ℝ)^(j+n*exponentCost h)*U.card≤C.card
  lowerD : (1/2:ℝ)^(j+n*exponentCost h)*V.card≤D.card
  peak : (2:ℝ)^n*σ₀ ≤ pairMean A C D

structure Outcome (A : Finset G) (Boxes : ℕ→Finset G→Finset G→Prop)
    (h j : ℕ) (σ₀ : ℝ) where
  n : ℕ
  steps : n≤h
  U : Finset G
  V : Finset G
  Y : Finset G
  Z : Finset G
  σ : ℝ
  boxes : Boxes n U V
  ysub : Y⊆U
  zsub : Z⊆V
  yne : Y.Nonempty
  zne : Z.Nonempty
  lowerY : (1/2:ℝ)^(j+(n+1)*exponentCost h)*U.card≤Y.card
  lowerZ : (1/2:ℝ)^(j+(n+1)*exponentCost h)*V.card≤Z.card
  peak : (2:ℝ)^n*σ₀≤σ
  cap : σ≤A.card
  hit : 1-1/128≤fraction Y Z (levelSet A Y Z ((1-1/128)*σ)) 0
  selfY : pairMean A Y Y≤5*σ
  selfZ : pairMean A Z Z≤5*σ

/-- Stop with a popular high level and two controlled self-energies, after
at most h actual doublings; the radius expense can therefore also be charged
to the logarithm of the final peak. Each stage uses 1024 shifts. -/
theorem iterate [Fintype G] (A : Finset G) (hA : A.Nonempty)
    (Boxes : ℕ→Finset G→Finset G→Prop) (shrink : CanRefine Boxes) (h j : ℕ)
    (σ₀ : ℝ) (floor' : (1/2:ℝ)^h*A.card≤σ₀) (start : Candidate A Boxes h j σ₀ 0) :
    Nonempty (Outcome A Boxes h j σ₀) := by
  classical
  have ha : 0<(A.card:ℝ) := by exact_mod_cast hA.card_pos
  have pos : 0<σ₀ := lt_of_lt_of_le (by positivity) floor'
  by_contra none
  have states : ∀n, Nonempty (Candidate A Boxes h j σ₀ n) := by
    intro n
    induction n with
    | zero => exact ⟨start⟩
    | succ n ih =>
      obtain ⟨X⟩ := ih
      let σ := pairMean A X.C X.D
      have cap : σ≤A.card := pairMean_le .. 
      have growth : σ₀≤σ := (le_mul_of_one_le_left pos.le
        (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans X.peak
      have hs : 0<σ := pos.trans_le growth
      have hp : ((X.C.card:ℝ)*X.D.card)*σ^1 ≤ pairs X.C X.D (fun d => (diffCount A d:ℝ)^1) := by
        simp only [pow_one,mul_comm ((X.C.card:ℝ)*X.D.card),σ,pairMean_mul,le_refl]
      have moment := moment_mono A X.C X.D (p:=1) (q:=1024) (by decide) (by decide)
        X.cne X.dne hs.le hp
      obtain ⟨s,ys,zs,err⟩ := sift_high_moment A X.C X.D 1024 hA X.cne X.dne hs
        (show (1/128:ℝ)<1 by norm_num) moment
      let Y := sift A X.C s
      let Z := sift A X.D s
      have yn : Y.Nonempty := by
        have hcp : 0<(X.C.card:ℝ) := by exact_mod_cast X.cne.card_pos
        have hy : 0<(Y.card:ℝ) := lt_of_lt_of_le (by positivity) ys
        exact card_pos.mp (by exact_mod_cast hy)
      have zn : Z.Nonempty := by
        have hcp : 0<(X.D.card:ℝ) := by exact_mod_cast X.dne.card_pos
        have hz : 0<(Z.card:ℝ) := lt_of_lt_of_le (by positivity) zs
        exact card_pos.mp (by exact_mod_cast hz)
      have ysub : Y⊆X.U := (sift_subset ..).trans X.csub
      have zsub : Z⊆X.V := (sift_subset ..).trans X.dsub
      let e := j+n*exponentCost h+1024*h+2
      have ysize : (1/2:ℝ)^e*X.U.card≤Y.card := size_after ha (floor'.trans growth) X.lowerC ys
      have zsize : (1/2:ℝ)^e*X.V.card≤Z.card := size_after ha (floor'.trans growth) X.lowerD zs
      have idexp : j+(n+1)*exponentCost h=h+e := by dsimp [e,exponentCost]; ring
      have weaken (W H : Finset G) (hw : (1/2:ℝ)^e*W.card≤H.card) :
          (1/2:ℝ)^(j+(n+1)*exponentCost h)*W.card≤H.card := by
        rw [idexp,pow_add,mul_assoc]
        exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans hw
      have force (W C : Finset G) (choice : W=X.U ∨ W=X.V) (sub : C⊆W)
          (hne : C.Nonempty) (size : (1/2:ℝ)^e*W.card≤C.card) (big : 5*σ≤pairMean A C C) :
          Nonempty (Candidate A Boxes h j σ₀ (n+1)) := by
        rcases shrink n X.U X.V X.boxes W choice with same | ⟨V,T,hV,cover,outer,next⟩
        · refine ⟨⟨W,W,C,C,same,sub,sub,hne,hne,weaken W C size,weaken W C size,?_⟩⟩
          rw [pow_succ]
          nlinarith only [big,X.peak,hs,show σ=pairMean A X.C X.D by rfl]
        obtain ⟨y,hy,hd,pg⟩ := narrow A C W V T hne hV (fun z hz=>cover z (sub hz))
          outer (by positivity : 0<(1/2:ℝ)^h) (by positivity : 0<(1/2:ℝ)^e) hs
          size (floor'.trans growth) big
        have win : (window C V y).Nonempty := by
          have hv : 0<(V.card:ℝ) := by exact_mod_cast hV.card_pos
          have hn : 0<((window C V y).card:ℝ) := lt_of_lt_of_le (by positivity) hd
          exact card_pos.mp (by exact_mod_cast hn)
        refine ⟨⟨W,_,C,window C V y,next y hy,sub,window_subset ..,hne,win,weaken W C size,?_,?_⟩⟩
        · simpa only [idexp,pow_add,card_image_of_injective _ (add_left_injective y)] using hd
        · rw [pow_succ]
          nlinarith only [pg,X.peak,show σ=pairMean A X.C X.D by rfl]
      by_cases hy : pairMean A Y Y≤5*σ
      · by_cases hz : pairMean A Z Z≤5*σ
        · exfalso
          apply none
          have bnd : 4*(1-(1/128:ℝ))^1024≤1/128 := by
            have one : (1-(1/128:ℝ))^128≤1/2 := by norm_num
            have pow := pow_le_pow_left₀ (by positivity : 0≤(1-(1/128:ℝ))^128) one 8
            rw [show 1024=128*8 by decide,pow_mul]
            linarith
          have hit := fraction_levelSet A Y Z yn zn
            (err.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bnd
              (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
          exact ⟨⟨n,stage_bound ha floor' (X.peak.trans cap),X.U,X.V,Y,Z,σ,X.boxes,ysub,zsub,
            yn,zn,weaken _ _ ysize,weaken _ _ zsize,X.peak,cap,hit,hy,hz⟩⟩
        · exact force X.V Z (.inr rfl) zsub zn zsize (le_of_not_ge hz)
      · exact force X.U Y (.inl rfl) ysub yn ysize (le_of_not_ge hy)
  obtain ⟨X⟩ := states (h+1)
  have impossible := stage_bound ha floor' (X.peak.trans (pairMean_le ..))
  omega

/-- Both sampling domains are translates of a common fixed finite set. -/
def translates (B : Finset G) (_ : ℕ) (U V : Finset G) : Prop :=
  (∃u,U=B.image (fun b=>b+u)) ∧ (∃v,V=B.image (fun b=>b+v))

theorem fixed [Fintype G] (A B C D : Finset G) (u v : G) (hA : A.Nonempty)
    (hC : C.Nonempty) (hD : D.Nonempty) (h j : ℕ) (σ₀ : ℝ)
    (floor' : (1/2:ℝ)^h*A.card≤σ₀) (initial : σ₀≤pairMean A C D)
    (csub : C⊆B.image (fun b=>b+u)) (dsub : D⊆B.image (fun b=>b+v))
    (lc : (1/2:ℝ)^j*B.card≤C.card) (ld : (1/2:ℝ)^j*B.card≤D.card) :
    Nonempty (Outcome A (translates B) h j σ₀) := by
  apply iterate A hA _ _ h j σ₀ floor'
  · refine ⟨_,_,C,D,⟨⟨u,rfl⟩,⟨v,rfl⟩⟩,csub,dsub,hC,hD,?_,?_,?_⟩
    · simpa only [zero_mul,add_zero,card_image_of_injective _ (add_left_injective u)] using lc
    · simpa only [zero_mul,add_zero,card_image_of_injective _ (add_left_injective v)] using ld
    · simpa using initial
  · intro n U V h W choice
    rcases choice with rfl | rfl
    · exact .inl ⟨h.1,h.1⟩
    · exact .inl ⟨h.2,h.2⟩

end Erdos142EnergyPump
