import Erdos142PopularPeriods

/-! A progression-free set has small average self-overlap on every sufficiently
high dimensional Boolean cube of nonzero shifts, including cubes with repeated
directions. A telescoping sum of squared first differences finds a direction
in which the averaged indicator changes little. -/
noncomputable section
namespace Erdos142CubePeriods
open Finset Erdos142General Erdos142General.Folds Erdos142Sifting
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]

def mass (f : G → ℝ) : ℝ := ∑ x, (f x)^2
def step (h : G) (f : G → ℝ) (x : G) := (f x + f (x+h))/2
def delta (h : G) (f : G → ℝ) (x : G) := f (x+h)-f x

def cube : List G → (G → ℝ) → G → ℝ
  | [], f => f
  | h :: t, f => step h (cube t f)

private theorem budget (h : G) (f : G → ℝ) :
    mass (delta h f) + 4*mass (step h f) = 4*mass f := by
  unfold mass
  rw [mul_sum, ←sum_add_distrib]
  calc
    _ = ∑ x : G, (2*(f x)^2 + 2*(f (x+h))^2) := by
      apply sum_congr rfl
      intro x _
      simp only [delta,step]; ring
    _ = _ := by
      have eq : (∑ x : G,(f (x+h))^2) = ∑ x : G,(f x)^2 := Equiv.sum_comp (Equiv.addRight h) (fun x => (f x)^2)
      rw [sum_add_distrib,←mul_sum,←mul_sum,eq]
      ring

private theorem contraction (h : G) (f : G → ℝ) : mass (step h f) ≤ mass f := by
  have nn : 0≤ mass (delta h f) := sum_nonneg (fun _ _ => sq_nonneg _)
  linarith [budget h f]

omit [Fintype G] in
private theorem commute (h d : G) (f : G → ℝ) :
    delta d (step h f) = step h (delta d f) := by
  funext x
  simp only [step,delta,add_right_comm x d h]; ring

private theorem sum_mono {ι : Type*} (t : List ι) {f g : ι → ℝ}
    (h : ∀ i ∈ t, f i ≤ g i) : (t.map f).sum ≤ (t.map g).sum := by
  induction t with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- The sum counts each listed direction at its multiplicity. -/
theorem gradients (t : List G) (f : G → ℝ) :
    (t.map (fun h => mass (delta h (cube t f)))).sum + 4*mass (cube t f) ≤ 4*mass f := by
  induction t with
  | nil => simp [cube]
  | cons h t ih =>
    let g := cube t f
    have old := sum_mono t (f:=fun d => mass (delta d (step h g)))
      (g:=fun d => mass (delta d g)) (fun d _ => by rw [commute]; exact contraction ..)
    have new := contraction h (delta h g)
    have eq := budget h g
    simp only [cube,List.map_cons,List.sum_cons,commute h h]
    change mass (step h (delta h g)) + _ + 4*mass (step h g) ≤ _
    change _ + 4*mass g ≤ _ at ih
    linarith only [ih,eq,new,old]

private theorem constant_sum {ι : Type*} (t : List ι) (c : ℝ) :
    (t.map (fun _ => c)).sum = t.length*c := by
  induction t with
  | nil => simp
  | cons a t ih => simp [add_mul,add_comm]

private theorem small_direction (t : List G) (nt : t ≠ []) (f : G → ℝ) :
    ∃ d∈t, (t.length:ℝ)*mass (delta d (cube t f)) ≤ 4*mass f := by
  have nn : 0≤ mass (cube t f) := sum_nonneg (fun _ _ => sq_nonneg _)
  have tot := gradients t f
  let cost (d : G) := mass (delta d (cube t f))
  have lp : 0<(t.length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr nt
  by_contra! bad
  obtain ⟨a,s,rfl⟩ := List.exists_cons_of_ne_nil nt
  let c := 4*mass f / ((a::s).length:ℝ)
  have lt (d) (hd : d∈a::s) : c<cost d :=
    (div_lt_iff₀ lp).mpr (by simpa only [mul_comm] using bad d hd)
  have ss := sum_mono s (f:=fun _=>c) (g:=cost) (fun d hd=>(lt d (by simp [hd])).le)
  have sa := lt a (by simp)
  have strict : ((a::s).map (fun _=>c)).sum < ((a::s).map cost).sum :=
    add_lt_add_of_lt_of_le sa ss
  rw [constant_sum] at strict
  have ce : ((a::s).length:ℝ)*c=4*mass f := by dsimp [c]; field_simp
  rw [ce] at strict
  change _ + 4*mass (cube (a::s) f) ≤ _ at tot
  linarith only [strict,tot,nn]

def readSum (A : Finset G) (f : G → ℝ) (b : G) := ∑ x∈A,f (x+b)

private theorem read_step (A : Finset G) (f : G → ℝ) (b d : G) :
    readSum A f b - readSum A f (b+d) ≤ Real.sqrt ((A.card:ℝ)*mass (delta d f)) := by
  have small : (∑x∈A,(delta d f (x+b))^2) ≤ mass (delta d f) := calc
    _ ≤ ∑x : G, (delta d f (x+b))^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := Equiv.sum_comp (Equiv.addRight b) (fun x => (delta d f x)^2)
  have h := (sq_sum_le_card_mul_sum_sq (s:=A) (f:=fun x => delta d f (x+b))).trans
    (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _))
  have dif : ∑x∈A,delta d f (x+b) = readSum A f (b+d)-readSum A f b := by
    simp only [delta,readSum,add_assoc,sum_sub_distrib]
  rw [dif] at h
  exact Real.le_sqrt_of_sq_le (by nlinarith only [h])

private theorem walk (A : Finset G) (f : G → ℝ) (b d : G) (n : ℕ) :
    readSum A f b ≤ readSum A f (b+n • d) + n*Real.sqrt ((A.card:ℝ)*mass (delta d f)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have next := read_step A f (b+n • d) d
    rw [succ_nsmul,←add_assoc,Nat.cast_succ]
    linarith

omit [Fintype G] in
private theorem read_cube (A : Finset G) (t : List G) (f : G → ℝ) (b : G) :
    readSum A (cube t f) b = cube t (readSum A f) b := by
  induction t generalizing b with
  | nil => rfl
  | cons h t ih =>
    change (∑ x∈A,(cube t f (x+b)+cube t f (x+b+h))/2) = _
    simp only [cube,step,←ih,readSum,add_assoc,←sum_div,sum_add_distrib]

variable {p : ℕ} [Fact p.Prime]
private def ind (A : Finset (ZMod p)) (x : ZMod p) : ℝ := if x∈A then 1 else 0

private theorem card_mass (A : Finset (ZMod p)) : mass (ind A) = A.card := by
  simp [mass,ind,ite_pow]

private theorem read_ind (A : Finset (ZMod p)) : readSum A (ind A) = fun b => (diffCount A b:ℝ) := by
  funext b; simp [readSum,ind,diffCount]

private theorem local_cap {k L : ℕ} (hk : 2≤k) (hp : L≤p) (A : Finset (ZMod p))
    (cap : Free k A) (d : ZMod p) (nd : d≠0) (t : List (ZMod p)) (b : ZMod p) :
    (∑j : Fin L, cube t (fun y => (diffCount A y:ℝ)) (b+j.val • d)) ≤ (A.card:ℝ)*r k L := by
  induction t generalizing b with
  | nil =>
    simpa only [cube,nsmul_eq_mul,←Nat.cast_sum,←Nat.cast_mul,Nat.cast_le] using
      Erdos142PopularPeriods.along_shift hk hp A cap b d nd
  | cons h t ih =>
    have e (j : Fin L) : b+j.val • d+h = b+h+j.val • d := add_right_comm ..
    simp only [cube,step,e,←sum_div,sum_add_distrib]
    linarith [ih b,ih (b+h)]

/-- The average uses all Boolean choices with their multiplicities. The
estimate is uniform in the offset and in every list of nonzero directions. -/
theorem cube_bound {k L : ℕ} (hk : 2≤k) (hp : L≤p) (A : Finset (ZMod p))
    (cap : Free k A) (t : List (ZMod p)) (nz : ∀ d∈t,d≠0) (b : ZMod p) :
    Real.sqrt t.length * ((L:ℝ)*cube t (fun y => (diffCount A y:ℝ)) b -
      (A.card:ℝ)*r k L) ≤ 2*(L:ℝ)^2*A.card := by
  by_cases empty : t=[]
  · subst t; simp; positivity
  let f := cube t (ind A)
  obtain ⟨d,hd,sm⟩ := small_direction t empty (ind A)
  rw [card_mass] at sm
  change (t.length:ℝ)*mass (delta d f) ≤ _ at sm
  let v := Real.sqrt ((A.card:ℝ)*mass (delta d f))
  have vpos : 0≤v := Real.sqrt_nonneg _
  have root := Real.sqrt_nonneg (t.length:ℝ)
  have sol : Real.sqrt t.length * v ≤ 2*A.card := by
    have en : 0≤ mass (delta d f) := sum_nonneg (fun _ _ => sq_nonneg _)
    have z := mul_le_mul_of_nonneg_left sm (Nat.cast_nonneg A.card : 0≤(A.card:ℝ))
    have one := Real.sq_sqrt (show 0≤(t.length:ℝ) by positivity)
    have two := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg A.card) en)
    change v^2=_ at two
    have square : (Real.sqrt t.length*v)^2 ≤ (2*(A.card:ℝ))^2 := by
      rw [mul_pow,one,two]; nlinarith only [z]
    nlinarith only [square,mul_nonneg root vpos,Nat.cast_nonneg (α:=ℝ) A.card]
  have fold (x : ZMod p) : readSum A f x = cube t (fun y => (diffCount A y:ℝ)) x := by
    rw [show f=cube t (ind A) from rfl,read_cube,read_ind]
  have each (j : Fin L) : readSum A f b ≤
      cube t (fun y => (diffCount A y:ℝ)) (b+j.val • d) + (L:ℝ)*v := by
    have a := walk A f b d j.val
    rw [fold (b+j.val • d)] at a
    exact a.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_lt j.isLt)) vpos) _)
  have sum := sum_le_sum (s:=univ) (fun j _=>each j)
  rw [sum_add_distrib] at sum
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,fold] at sum
  have loc := local_cap hk hp A cap d (nz d hd) t b
  simp only [nsmul_eq_mul] at loc
  have gap : (L:ℝ)*cube t (fun y => (diffCount A y:ℝ)) b - (A.card:ℝ)*r k L ≤ (L:ℝ)^2*v := by
    linarith only [sum,loc]
  exact (mul_le_mul_of_nonneg_left gap root).trans (by
    have z := mul_le_mul_of_nonneg_left sol (sq_nonneg (L:ℝ))
    nlinarith only [z])

end Erdos142CubePeriods
