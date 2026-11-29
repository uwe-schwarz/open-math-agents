import Erdos142PencilIncidence

/-! Decoding an increase in a product average to one scalar source. The loss in
the density ratio depends on a spanning list of columns of the linear observation. -/
noncomputable section
namespace Erdos142PencilDecoding
open Finset
open scoped Classical

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]

/-- The distribution w along the scalar direction c, applied to an observable. -/
def step (w : F → ℝ) (c : V) (f : V → ℝ) (x : V) : ℝ :=
  ∑ t,w t * f (x+t • c)

def walk (w : F → ℝ) : List V → (V → ℝ) → V → ℝ
  | [], f => f
  | c::rest, f => step w c (walk w rest f)

def uniform (F : Type*) [Fintype F] (_ : F) : ℝ := (Fintype.card F : ℝ)⁻¹

private theorem commute (u w : F→ℝ) (c d : V) (f : V→ℝ) :
    step u c (step w d f)=step w d (step u c f) := by
  funext x
  unfold step
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  rw [show x+t • c+s • d=x+s • d+t • c by abel]; ring

private theorem commute_walk (u w : F→ℝ) (c : V) (L : List V) (f : V→ℝ) :
    step u c (walk w L f)=walk w L (step u c f) := by
  induction L with
  | nil => rfl
  | cons d L ih => simp only [walk,←ih,commute u w c d]

private theorem step_mono (w : F→ℝ) (wn : ∀t,0≤w t) (c : V) {f g : V→ℝ} (h : f≤g) :
    step w c f ≤ step w c g := fun _ =>
  sum_le_sum (fun t _=>mul_le_mul_of_nonneg_left (h _) (wn t))

theorem walk_mono (w : F→ℝ) (wn : ∀t,0≤w t) (L : List V) {f g : V→ℝ} (h : f≤g) :
    walk w L f ≤ walk w L g := by
  induction L with
  | nil => exact h
  | cons c L ih => exact step_mono w wn c ih

private theorem step_scale (w : F→ℝ) (c : V) (f : V→ℝ) (k : ℝ) :
    step w c (fun x=>k*f x)=fun x=>k*step w c f x := by
  funext x; simp only [step,mul_sum]; exact sum_congr rfl (fun _ _=>by ring)

theorem walk_scale (w : F→ℝ) (L : List V) (f : V→ℝ) (k : ℝ) :
    walk w L (fun x=>k*f x)=fun x=>k*walk w L f x := by
  induction L with
  | nil => rfl
  | cons c L ih => simp only [walk,ih,step_scale]

theorem step_uniform (c : V) (f : V→ℝ) (x : V) (s : F) :
    step (uniform F) c f (x+s • c)=step (uniform F) c f x := by
  unfold step
  rw [←Equiv.sum_comp (Equiv.addLeft s) (fun t:F=>uniform F t*f (x+t • c))]
  apply sum_congr rfl
  intro t _
  change _ = uniform F t * f (x+(s+t) • c)
  rw [add_smul,←add_assoc]

private theorem basis_invariance (P : List V) (f : V→ℝ) {c : V} (mem : c∈P) (t : F) (x : V) :
    walk (uniform F) P f (x+t • c)=walk (uniform F) P f x := by
  induction P generalizing x with
  | nil => simp at mem
  | cons d P ih =>
    rcases List.mem_cons.mp mem with eq|h
    · subst d; exact step_uniform .. 
    · simp only [walk,step]
      exact sum_congr rfl (fun z _=>by
        rw [show x+t • c+z • d=x+z • d+t • c by abel,ih h])

private theorem span_invariance (P : List V) (f : V→ℝ) {c : V}
    (mem : c∈Submodule.span F {v | v∈P}) :
    ∀ (t : F) (x : V),walk (uniform F) P f (x+t • c)=walk (uniform F) P f x := by
  induction mem using Submodule.span_induction with
  | mem c hc => exact basis_invariance P f hc
  | zero => simp
  | add c d _ _ ih₁ ih₂ => intro t x; rw [smul_add,←add_assoc,ih₂,ih₁]
  | smul t c _ ih => intro u x; rw [smul_smul,ih]

private theorem discard (w : F→ℝ) (wn : (∑ t,w t)=1) (P Q : List V) (f : V→ℝ)
    (inside : ∀ c∈Q,c∈Submodule.span F {v | v∈P}) :
    walk w Q (walk (uniform F) P f)=walk (uniform F) P f := by
  induction Q with
  | nil => rfl
  | cons c Q ih =>
    rw [walk,ih (fun d hd=>inside _ (List.mem_cons_of_mem c hd))]
    funext x
    simp only [step,span_invariance P f (inside c List.mem_cons_self),←sum_mul,wn,one_mul]

theorem walk_append (w : F→ℝ) (P Q : List V) (f : V→ℝ) :
    walk w (P++Q) f=walk w P (walk w Q f) := by
  induction P with
  | nil => rfl
  | cons c P ih => simp only [List.cons_append,walk,ih]

/-- A scalar bound for all translates of each pivot test implies a product
bound with one loss per pivot column. -/
theorem pivot_bound (w : F→ℝ) (wn : ∀t,0≤w t) (P : List V) (f : V→ℝ)
    {g : ℝ} (gn : 0≤g)
    (scalar : ∀ c∈P, ∀ x,step w c f x ≤ g*step (uniform F) c f x) :
    ∀ x, walk w P f x ≤ g^P.length*walk (uniform F) P f x := by
  induction P with
  | nil => simp [walk]
  | cons c P ih =>
    intro x
    have sc := scalar c List.mem_cons_self
    have rest := ih (fun v hv=>scalar v (List.mem_cons_of_mem c hv))
    have step_rest := step_mono (uniform F) (by intro t; exact inv_nonneg.mpr (Nat.cast_nonneg _))
      c (show walk w P f ≤ (fun u=>g^P.length*walk (uniform F) P f u) from rest) x
    rw [step_scale] at step_rest
    calc
      _ = walk w P (step w c f) x := congrFun (commute_walk w w c P f) x
      _ ≤ walk w P (fun y=>g*step (uniform F) c f y) x := walk_mono w wn P sc x
      _ = g*step (uniform F) c (walk w P f) x := by rw [walk_scale,commute_walk]
      _ ≤ g*(g^P.length*step (uniform F) c (walk (uniform F) P f) x) :=
        mul_le_mul_of_nonneg_left step_rest gn
      _ = _ := by simp [walk,pow_succ]; ring

/-- An observed gain over uniform on a product of copies of a source forces a
gain on that very same one-dimensional source. Nonpivot columns can be arbitrary
linear combinations of the pivots, with no cost in the exponent. -/
theorem source_increment (w : F→ℝ) (wn : ∀t,0≤w t) (mass : (∑t,w t)=1)
    (P Q : List V) (inside : ∀ c∈Q,c∈Submodule.span F {v | v∈P})
    (f : V→ℝ) {g : ℝ} (gn : 0≤g) (x : V)
    (gain : g^P.length*walk (uniform F) (Q++P) f x < walk w (Q++P) f x) :
    ∃ c∈P, ∃y, g*step (uniform F) c f y < step w c f y := by
  classical
  by_contra! failed
  have u : (∑t : F,uniform F t)=1 := by simp [uniform,Fintype.card_ne_zero]
  rw [walk_append,discard _ u _ _ _ inside,walk_append] at gain
  have bd := walk_mono w wn Q (show walk w P f ≤
    (fun z=>g^P.length*walk (uniform F) P f z) from pivot_bound w wn P f gn failed) x
  rw [walk_scale,discard _ mass _ _ _ inside] at bd
  exact gain.not_ge bd

/-- Accumulated additive error from a list of n scalar comparisons. -/
def budget (g : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 1+g*budget g n

private theorem uniform_mass : (∑t : F,uniform F t)=1 := by
  simp [uniform,Fintype.card_ne_zero]

private theorem step_affine (w : F→ℝ) (mass : (∑t,w t)=1) (c : V) (f : V→ℝ) (a b : ℝ) :
    step w c (fun x=>a*f x+b)=fun x=>a*step w c f x+b := by
  funext x
  simp only [step,mul_add,sum_add_distrib,←sum_mul,mass,one_mul,mul_sum]
  congr 1; exact sum_congr rfl (fun _ _=>by ring)

private theorem walk_affine (w : F→ℝ) (mass : (∑t,w t)=1) (L : List V) (f : V→ℝ) (a b : ℝ) :
    walk w L (fun x=>a*f x+b)=fun x=>a*walk w L f x+b := by
  induction L with
  | nil => rfl
  | cons c L ih => simp only [walk,ih,step_affine w mass]

private theorem pivot_error (w : F→ℝ) (wn : ∀t,0≤w t) (mass : (∑t,w t)=1)
    (P : List V) (f : V→ℝ) {g e : ℝ} (gn : 0≤g)
    (scalar : ∀ c∈P, ∀ x,step w c f x ≤ g*step (uniform F) c f x+e) :
    ∀ x, walk w P f x ≤ g^P.length*walk (uniform F) P f x+e*budget g P.length := by
  induction P with
  | nil => simp [walk,budget]
  | cons c P ih =>
    intro x
    have sc := scalar c List.mem_cons_self
    have rest := ih (fun v hv=>scalar v (List.mem_cons_of_mem c hv))
    have step_rest := step_mono (uniform F) (by intro t; exact inv_nonneg.mpr (Nat.cast_nonneg _))
      c (show walk w P f ≤ (fun z=>g^P.length*walk (uniform F) P f z+e*budget g P.length) from rest) x
    rw [step_affine _ uniform_mass] at step_rest
    calc
      _ = walk w P (step w c f) x := congrFun (commute_walk w w c P f) x
      _ ≤ walk w P (fun y=>g*step (uniform F) c f y+e) x := walk_mono w wn P sc x
      _ = g*step (uniform F) c (walk w P f) x+e := by rw [walk_affine w mass,commute_walk]
      _ ≤ g*(g^P.length*step (uniform F) c (walk (uniform F) P f) x+
        e*budget g P.length)+e := by linarith only [mul_le_mul_of_nonneg_left step_rest gn]
      _ = _ := by simp only [walk,List.length_cons,budget,pow_succ]; ring

/-- The returned slice has an absolute surplus e. A source with density at
least 1/M therefore gives the slice positive baseline mass at least e/M.
This prevents a high relative gain from coming solely from negligible slices. -/
theorem source_gain_and_mass (w : F→ℝ) (wn : ∀t,0≤w t) (mass : (∑t,w t)=1)
    {M : ℝ} (cap : ∀ t,w t≤M*uniform F t) (P Q : List V)
    (inside : ∀ c∈Q,c∈Submodule.span F {v | v∈P}) (f : V→ℝ) (fnn : ∀ x,0≤f x)
    {g e : ℝ} (gn : 0≤g) (x : V)
    (gain : g^P.length*walk (uniform F) (Q++P) f x+e*budget g P.length <
      walk w (Q++P) f x) :
    ∃ c∈P, ∃y, g*step (uniform F) c f y+e < step w c f y ∧
      e < M*step (uniform F) c f y := by
  classical
  have bad : ¬∀ c∈P,∀y,step w c f y≤g*step (uniform F) c f y+e := by
    intro h
    rw [walk_append,discard _ uniform_mass _ _ _ inside,walk_append] at gain
    have bd := walk_mono w wn Q (show walk w P f ≤
      (fun z=>g^P.length*walk (uniform F) P f z+e*budget g P.length) from
        pivot_error w wn mass P f gn h) x
    rw [walk_affine _ mass,discard _ mass _ _ _ inside] at bd
    exact gain.not_ge bd
  push Not at bad
  obtain ⟨c,hc,y,strict⟩ := bad
  refine ⟨c,hc,y,strict,?_⟩
  have ref0 : 0 ≤ step (uniform F) c f y := sum_nonneg (fun s _=>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (fnn _))
  have upper : step w c f y≤M*step (uniform F) c f y := by
    unfold step; rw [mul_sum]
    exact sum_le_sum (fun t _=>by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (cap t) (fnn _))
  linarith [mul_nonneg gn ref0]

/-- Additive convolution of two probability weights (or signed weights). -/
def convolve (u v : F→ℝ) (z : F) := ∑s,u s*v (z-s)

private theorem step_convolve (u v : F→ℝ) (c : V) (f : V→ℝ) :
    step (convolve u v) c f=step u c (step v c f) := by
  funext y
  unfold step convolve
  simp only [sum_mul,mul_sum]
  rw [sum_comm (f:=fun z s : F=>u s*v (z-s)*f (y+z • c))]
  apply sum_congr rfl; intro s _
  rw [←Equiv.sum_comp (Equiv.addRight s) (fun z : F=>u s*v (z-s)*f (y+z • c))]
  simp only [Equiv.coe_addRight,add_sub_cancel_right,add_smul]
  exact sum_congr rfl (fun t _=>by rw [show y+(t • c+s • c)=y+s • c+t • c by abel]; ring)

/-- Smoothing a decoded scalar test transfers its gain to a translate of the
chosen scalar smoothing law. For the uniform measure on a symmetric Bohr set,
the conclusion gives an ordinary relative density increase on a Bohr translate. -/
theorem homogeneous (w b : F→ℝ) (wn : ∀t,0≤w t) (c : V) (f : V→ℝ) (fnn : ∀x,0≤f x)
    {G κ : ℝ} (kp : 0<κ) (stable : ∀x,κ*f x≤ step b c f x) (y : V)
    (gain : G*step (uniform F) c f y < step w c f y) :
    ∃z : F,κ*G*uniform F z < convolve w b z := by
  by_contra! small
  have hi := step_mono w wn c (show (fun x=>κ*f x)≤ step b c f from stable) y
  rw [step_scale,←step_convolve] at hi
  have upper : step (convolve w b) c f y ≤ (κ*G)*step (uniform F) c f y := by
    simp only [step,mul_sum]
    apply sum_le_sum
    intro t _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (small t) (fnn _)
  have strict := mul_lt_mul_of_pos_left gain kp
  linarith only [hi,upper,strict]

section Mixed
variable {ι : Type*}

/-- An observation of independent scalar coordinates with site-specific laws. -/
def mixed (c : ι→V) (w : ι→F→ℝ) : List ι → (V→ℝ) → V→ℝ
  | [], f => f
  | i::L, f => step (w i) (c i) (mixed c w L f)

private theorem mixed_commute (c : ι→V) (w : ι→F→ℝ) (u : F→ℝ) (b : V)
    (L : List ι) (f : V→ℝ) :
    step u b (mixed c w L f)=mixed c w L (step u b f) := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [mixed,←ih,commute u (w i) b (c i)]

private theorem mixed_mono (c : ι→V) (w : ι→F→ℝ) (wn : ∀i t,0≤w i t)
    (L : List ι) {f g : V→ℝ} (h : f≤g) : mixed c w L f ≤ mixed c w L g := by
  induction L with
  | nil => exact h
  | cons i L ih => exact step_mono _ (wn i) _ ih

private theorem mixed_scale (c : ι→V) (w : ι→F→ℝ) (L : List ι) (f : V→ℝ) (a : ℝ) :
    mixed c w L (fun x=>a*f x)=fun x=>a*mixed c w L f x := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [mixed,ih,step_scale]

private theorem mixed_bound (c : ι→V) (w : ι→F→ℝ) (wn : ∀i t,0≤w i t)
    (P : List ι) (f : V→ℝ) (G : ι→ℝ) (gn : ∀i,0≤G i)
    (scalar : ∀i∈P,∀x,step (w i) (c i) f x≤G i * step (uniform F) (c i) f x) :
    ∀x,mixed c w P f x≤(P.map G).prod * walk (uniform F) (P.map c) f x := by
  induction P with
  | nil => simp [mixed,walk]
  | cons i P ih =>
    intro x
    have sc := scalar i List.mem_cons_self
    have rest := ih (fun j hj=>scalar j (List.mem_cons_of_mem i hj))
    have un : ∀t : F,0≤uniform F t := fun _=>inv_nonneg.mpr (Nat.cast_nonneg _)
    have sr := step_mono (uniform F) un (c i)
      (show mixed c w P f ≤ (fun z=>(P.map G).prod * walk (uniform F) (P.map c) f z) from rest) x
    rw [step_scale] at sr
    calc
      _ = mixed c w P (step (w i) (c i) f) x := congrFun (mixed_commute ..) x
      _ ≤ mixed c w P (fun z=>G i*step (uniform F) (c i) f z) x := mixed_mono c w wn P sc x
      _ = G i*step (uniform F) (c i) (mixed c w P f) x := by rw [mixed_scale,mixed_commute]
      _ ≤ G i*((P.map G).prod * step (uniform F) (c i) (walk (uniform F) (P.map c) f) x) :=
        mul_le_mul_of_nonneg_left sr (gn i)
      _ = _ := by simp [walk,mul_assoc]

private theorem discard_mixed (c : ι→V) (w : ι→F→ℝ) (mass : ∀i,(∑t,w i t)=1)
    (Q : List ι) (P : List V) (f : V→ℝ)
    (inside : ∀i∈Q,c i∈Submodule.span F {v | v∈P}) :
    mixed c w Q (walk (uniform F) P f)=walk (uniform F) P f := by
  induction Q with
  | nil => rfl
  | cons i Q ih =>
    rw [mixed,ih (fun j h=>inside j (List.mem_cons_of_mem i h))]
    funext x
    simp only [step,span_invariance P f (inside i List.mem_cons_self),←sum_mul,mass,one_mul]

variable [DecidableEq ι]

def maskedLaw (w : F→ℝ) (D : Finset ι) (i : ι) := if i∈D then w else uniform F

/-- Only marked pivot columns cost a factor in a fiber. Unmarked columns are
sampled uniformly from the start. The other marked columns can remain sampled
from the true source throughout. -/
theorem fiber_bound (c : ι→V) (w : F→ℝ) (wn : ∀t,0≤w t) (mass : (∑t,w t)=1)
    (P : Finset ι) (Q : List ι) (inside : ∀i∈Q,c i∈Submodule.span F {v | v∈P.toList.map c})
    (f : V→ℝ) (D : Finset ι) {G : ℝ} (gn : 0≤G)
    (scalar : ∀i∈P,∀y,step w (c i) f y ≤ G * step (uniform F) (c i) f y) (x : V) :
    mixed c (maskedLaw w D) Q (mixed c (maskedLaw w D) P.toList f) x ≤
      G^(P∩D).card * walk (uniform F) (P.toList.map c) f x := by
  let m (i : ι) : ℝ := if i∈D then G else 1
  have mn (i) : 0 ≤ m i := by by_cases hi : i∈D <;> simp [m,hi,gn]
  have law (i : ι) : (∑t,maskedLaw w D i t)=1 := by
    by_cases hi : i∈D <;> simp [maskedLaw,hi,mass,uniform_mass]
  have pos (i : ι) (t : F) : 0 ≤ maskedLaw w D i t := by
    by_cases hi : i∈D <;> simp [maskedLaw,hi,wn,uniform]
  have each (i) (hi : i∈P.toList) (y) :
      step (maskedLaw w D i) (c i) f y ≤ m i*step (uniform F) (c i) f y := by
    by_cases id : i∈D
    · simpa [m,maskedLaw,id] using scalar i (Finset.mem_toList.mp hi) y
    · simp [m,maskedLaw,id]
  have pw : (P.toList.map m).prod = G^(P∩D).card := by
    rw [Finset.prod_map_toList]
    simp [m,prod_ite_mem]
  have b := mixed_mono c (maskedLaw w D) pos Q
    (show mixed c (maskedLaw w D) P.toList f ≤
      (fun z=>(P.toList.map m).prod * walk (uniform F) (P.toList.map c) f z) from
        mixed_bound c _ pos _ f m mn each) x
  simpa only [mixed_scale,discard_mixed c _ law Q _ f inside,pw] using b

/-- A product density gain exceeding the projective incidence envelope forces a
density gain on an actual scalar source translate. The centers may depend on
the tag provided the uniform reference mass B is the same at every center. -/
theorem projective_source {T : Type*} [Fintype T] [Nonempty T] (D : T→Finset ι)
    (c : ι→V) (w : F→ℝ) (wn : ∀t,0≤w t) (mass : (∑t,w t)=1)
    (P : Finset ι) (Q : List ι) (inside : ∀i∈Q,c i∈Submodule.span F {v | v∈P.toList.map c})
    (q : ℕ) (single : ∀ j∈P,(univ.filter (fun v=>j∈D v)).card≤q+1)
    (pair : ∀i∈P,∀j∈P,i≠j → (univ.filter (fun v=>i∈D v ∧ j∈D v)).card≤1)
    (f : V→ℝ) (x : T→V) {B t : ℝ} (bn : 0≤B) (tn : 0≤t)
    (base : ∀v,walk (uniform F) (P.toList.map c) f (x v)=B)
    (gain : (Fintype.card T + q*P.card*t + ((1+t)^P.card-1))*B <
      ∑v : T,mixed c (maskedLaw w (D v)) Q (mixed c (maskedLaw w (D v)) P.toList f) (x v)) :
    ∃i∈P,∃y, (1+t)*step (uniform F) (c i) f y < step w (c i) f y := by
  classical
  by_contra! fail
  have b := sum_le_sum (s:=univ) fun v (_ : v∈univ) => fiber_bound c w wn mass P Q inside f (D v)
    (show 0≤1+t by linarith) fail (x v)
  simp_rw [base] at b
  rw [←sum_mul] at b
  exact gain.not_ge (b.trans (mul_le_mul_of_nonneg_right
    (Erdos142PencilIncidence.envelope D P q single pair tn) bn))

end Mixed
end Erdos142PencilDecoding
