import Erdos142LeafPacking
import Erdos142SubThreshold
import Erdos142BohrUpper

/-! # A three-halves plateau cannot persist at consecutive ternary scales

Two placements of six pieces of one actual extremizer bound its middle two
pieces by the excess at a larger scale. Applying the same placements after
reflection controls both sides simultaneously.
-/

namespace Erdos142TernaryPlateaus
open Finset Erdos142General Erdos142DensityCells Erdos142LeafPacking Erdos142BohrUpper
open Filter

private def diagrams : Fin 4 → Layout := ![
  ⟨![0,1,2,3,4,5,2,0,0],![0,1,2,3,4,5,15,23,26],![1,1,1,1,1,1,4,1,1],27⟩,
  ⟨![5,4,3,2,1,0,0,5,5],![26,25,24,23,22,21,8,3,0],![1,1,1,1,1,1,4,1,1],27⟩,
  ⟨![0,1,2,3,4,5,3,3,1],![0,1,2,3,4,5,15,21,25],![1,1,1,1,1,1,3,2,2],27⟩,
  ⟨![5,4,3,2,1,0,0,1,3],![26,25,24,23,22,21,9,4,0],![1,1,1,1,1,1,3,2,2],27⟩]

private theorem fits : ∀p i,(diagrams p).dst i+(diagrams p).width i≤(diagrams p).span := by decide
private theorem apart : ∀p i j,i≠j → (diagrams p).dst i+(diagrams p).width i≤(diagrams p).dst j ∨
    (diagrams p).dst j+(diagrams p).width j≤(diagrams p).dst i := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem compatible : ∀p i j l,(diagrams p).AllCompatible i j l := by unfold Layout.AllCompatible Layout.CompatibleFor; decide

private theorem piece_bound {A : Finset ℕ} (free : ThreeAPFree (A : Set ℕ))
    (s w : ℕ) : mass A s w≤rothNumberNat w := by
  have hf : ThreeAPFree ((A∩Ico s (s+w):Finset ℕ):Set ℕ) :=
    fun _ ha _ hb _ hc hh => free (mem_inter.mp ha).1 (mem_inter.mp hb).1 (mem_inter.mp hc).1 hh
  simpa [mass,addRothNumber_Ico] using hf.le_addRothNumber (inter_subset_right (s₁:=A) (s₂:=Ico s (s+w)))

/-- The middle third of a six-piece source is small if doubling its mass
nearly attains the extremum at four and a half times its width. -/
theorem middle (n : ℕ) {A : Finset ℕ} (fit : A⊆range (6*n)) (free : ThreeAPFree (A : Set ℕ)) :
    8*A.card+mass A (2*n) (2*n)≤4*rothNumberNat (27*n) := by
  let a (i : ℕ) := mass A (i*n) n
  have cells (i w : ℕ) : mass A (i*n) (w*n)=∑j∈range w,a (i+j) := by
    rw [←sum_cell_mass]
    simp only [a,Nat.add_mul]
  have row (p : Fin 4) := (diagrams p).packing_all (fits p) (apart p) (compatible p) n A free
  simp only [Layout.part_mass_all] at row
  simp_rw [cells] at row
  have one := row 0
  have two := row 1
  have three := row 2
  have four := row 3
  norm_num [diagrams,Fin.sum_univ_succ,sum_range_succ] at one two three four
  have total := cells 0 6
  have all : mass A 0 (6*n)=A.card := by simp [mass,inter_eq_left.mpr fit]
  simp only [zero_mul,all] at total
  norm_num [sum_range_succ] at total
  rw [cells]
  norm_num [sum_range_succ]
  omega

/-- The finite inequality driving the recurrence. -/
theorem spatial (n : ℕ) : 9*r 3 (6*n)≤4*r 3 (27*n)+2*r 3 (2*n) := by
  obtain ⟨A,fit,free,sz⟩ := r_spec (k:=3) (by decide) (6*n)
  have hfree := (apFree_three_iff A).mp free
  have m := middle n fit hfree
  have all : mass A 0 (6*n)=A.card := by simp [mass,inter_eq_left.mpr fit]
  have split : A.card=mass A 0 (2*n)+mass A (2*n) (2*n)+mass A (4*n) (2*n) := by
    rw [←all,show 6*n=4*n+2*n by omega,mass_add,zero_add,show 4*n=2*n+2*n by omega,mass_add,zero_add]
  have left := piece_bound hfree 0 (2*n)
  have right := piece_bound hfree (4*n) (2*n)
  rw [r_three_eq_roth (27*n),r_three_eq_roth (2*n),←sz]
  omega

/-- Additive growth across a three-halves dilation. -/
noncomputable def rise (n : ℕ) := r 3 (3*n)-r 3 (2*n)

private theorem rise_eq (n : ℕ) : r 3 (3*n)=r 3 (2*n)+rise n := by
  have := r_mono 3 (show 2*n≤3*n by omega)
  dsimp [rise]
  omega

private theorem upper (n : ℕ) : r 3 (3*n)≤2*r 3 n+rise n := by
  have split := r_add_le 3 n n (by decide)
  rw [rise_eq]
  simpa [two_mul] using Nat.add_le_add_right split (rise n)

/-- Any missing increase on two successive scales propagates backwards. -/
theorem recurrence (n : ℕ) : 2*rise n≤9*rise (3*n)+4*rise (9*n) := by
  have s := spatial n
  have a := upper (9*n)
  have b := rise_eq (3*n)
  have c := rise_eq n
  have d := upper (3*n)
  have e := r_ternary 3 (by decide) (3*n)
  norm_num [←Nat.mul_assoc] at a b d e
  omega

/-- The total additive increase in two ternary-related windows. -/
noncomputable def pairedRise (n : ℕ) := rise n+rise (3*n)

private theorem propagation (n : ℕ) : pairedRise n≤6*pairedRise (3*n) := by
  have e := recurrence n
  dsimp only [pairedRise]
  rw [show 3*(3*n)=9*n by omega]
  omega

private theorem climb (j : ℕ) : ∃Q : ℕ, ∀n : ℕ,
    r 3 (3^j*n)≤2^j*r 3 n+Q*pairedRise (3^j*n) := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨Q,rec⟩ := ih
    refine ⟨6*(2*Q+1),?_⟩
    intro n
    let x := 3^j*n
    have lift : r 3 (3*x)≤2*r 3 x+pairedRise x := by
      have := upper x
      dsimp [pairedRise]
      omega
    have rec' : r 3 x≤2^j*r 3 n+Q*pairedRise x := rec n
    have bound := Nat.mul_le_mul_left (2*Q+1) (propagation x)
    have pow3 : 3^(j+1)*n=3*x := by dsimp [x]; rw [pow_succ]; ring
    rw [pow3,pow_succ]
    calc
      _ ≤ _ := lift
      _ ≤ 2*(2^j*r 3 n+Q*pairedRise x)+pairedRise x := by omega
      _ = 2^j*2*r 3 n+(2*Q+1)*pairedRise x := by ring
      _ ≤ 2^j*2*r 3 n+(2*Q+1)*(6*pairedRise (3*x)) := Nat.add_le_add_left bound _
      _ = _ := by ring

private theorem on_grid : ∃L Q : ℕ, 0<L ∧ ∀n, r 3 (L*n)≤Q*pairedRise (L*n) := by
  obtain ⟨j,m,_,mp,fit,pilot⟩ := Erdos142SubThreshold.pilot_powers (q:=2) (L:=3) (by decide) (by decide)
  obtain ⟨Q,rec⟩ := climb j
  refine ⟨3^j,(2^j+1)*Q,by positivity,?_⟩
  intro n
  have big : (2^j+1)*r 3 n≤r 3 (3^j*n) := calc
    _ ≤ rothNumberNat m*r 3 n := Nat.mul_le_mul_right _ pilot
    _ ≤ r 3 ((2*m)*n) := Erdos142SubThreshold.pilot_lift (by decide) mp n
    _ ≤ _ := r_mono 3 (Nat.mul_le_mul_right _ fit)
  rw [Nat.add_mul,one_mul] at big
  have old : r 3 n≤Q*pairedRise (3^j*n) := by have := rec n; omega
  calc
    _ ≤ _ := rec n
    _ ≤ 2^j*(Q*pairedRise (3^j*n))+Q*pairedRise (3^j*n) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ old) _
    _ = _ := by ring

private theorem increase (u v : ℕ) : r 3 (u+v)≤r 3 u+v := by
  obtain ⟨A,sub,_,eq⟩ := r_spec (k:=3) (by decide) v
  have cap : r 3 v≤v := by simpa [eq] using card_le_card sub
  exact (r_add_le 3 u v (by decide)).trans (Nat.add_le_add_left cap _)

private theorem change (n t : ℕ) : rise n≤rise (n+t)+2*t := by
  have top := r_mono 3 (show 3*n≤3*(n+t) by omega)
  have low := increase (2*n) (2*t)
  rw [←Nat.mul_add] at low
  have a := rise_eq n
  have b := rise_eq (n+t)
  omega

/-- At every sufficiently large length, at least a fixed positive fraction of
the original mass occurs as growth across the two windows combined. -/
theorem relative : ∃Q : ℕ, 0<Q ∧ ∀ᶠ n : ℕ in atTop, r 3 n≤Q*pairedRise n := by
  obtain ⟨L,Q,lp,grid⟩ := on_grid
  refine ⟨2*Q+1,by omega,?_⟩
  filter_upwards [(r_tendsto 3 (by decide)).eventually_ge_atTop (2*(Q*(8*L)+L))] with n hn
  let u := L*(n/L)
  let t := n%L
  have ut : u+t=n := Nat.div_add_mod n L
  have tl : t≤L := (Nat.mod_lt _ lp).le
  have a := change u t
  have b := change (3*u) (3*t)
  rw [←Nat.mul_add,ut] at b
  rw [ut] at a
  have paired : pairedRise u≤pairedRise n+8*L := by dsimp [pairedRise]; omega
  have est := (grid (n/L)).trans (Nat.mul_le_mul_left Q paired)
  have grow := increase u t
  rw [ut] at grow
  change r 3 u≤Q*(pairedRise n+8*L) at est
  rw [mul_add] at est
  rw [add_mul,one_mul,Nat.mul_assoc]
  omega

/-- Two consecutive three-halves ratios at scales separated by a factor of
three cannot both approach one. -/
theorem no_adjacent_plateaus : ∃c : ℝ, 1<c ∧ ∀ᶠ n : ℕ in atTop,
    c*r 3 (2*n)≤r 3 (3*n) ∨ c*r 3 (6*n)≤r 3 (9*n) := by
  obtain ⟨Q,qp,event⟩ := relative
  let e : ℝ := 1/(8*Q)
  have ep : 0<e := by dsimp [e]; positivity
  have prod : (8*(Q:ℝ))*e=1 := by dsimp [e]; field_simp
  refine ⟨1+e,by linarith,?_⟩
  filter_upwards [event] with n enough
  have bound : (r 3 n:ℝ)≤(Q:ℝ)*((rise n:ℝ)+rise (3*n)) := by exact_mod_cast enough
  have a : (r 3 (3*n):ℝ)=r 3 (2*n)+(rise n:ℝ) := by exact_mod_cast rise_eq n
  have b : (r 3 (9*n):ℝ)=r 3 (6*n)+(rise (3*n):ℝ) := by
    exact_mod_cast (by simpa [←Nat.mul_assoc] using rise_eq (3*n) : r 3 (9*n)=r 3 (6*n)+rise (3*n))
  have two : (r 3 (2*n):ℝ)≤2*r 3 n := by exact_mod_cast Erdos142SubThreshold.multiples (k:=3) (by decide) 2 n
  have six : (r 3 (6*n):ℝ)≤6*r 3 n := by exact_mod_cast Erdos142SubThreshold.multiples (k:=3) (by decide) 6 n
  by_contra! no
  have s : (rise n:ℝ)+rise (3*n)<e*(8*r 3 n) := by
    nlinarith only [no.1,no.2,a,b,mul_le_mul_of_nonneg_left two ep.le,mul_le_mul_of_nonneg_left six ep.le]
  have endgame := mul_lt_mul_of_pos_left s (by exact_mod_cast qp : (0:ℝ)<Q)
  nlinarith only [bound,endgame,congrArg (fun z : ℝ => z*r 3 n) prod]

/-- The unconditional lower factor at dilation `9/2` is strictly greater
than two. -/
theorem strict_four_and_a_half : ∃c : ℝ, 2<c ∧ ∀ᶠ n : ℕ in atTop, c*r 3 (2*n)≤r 3 (9*n) := by
  obtain ⟨Q,qp,event⟩ := relative
  let e : ℝ := 1/(4*Q)
  have ep : 0<e := by dsimp [e]; positivity
  have prod : (4*(Q:ℝ))*e=1 := by dsimp [e]; field_simp
  refine ⟨2+e,by linarith,?_⟩
  filter_upwards [event] with n enough
  have a := rise_eq n
  have b := rise_eq (3*n)
  have p := r_ternary 3 (by decide) (3*n)
  have q := r_ternary 3 (by decide) (2*n)
  norm_num [←Nat.mul_assoc] at b p q
  have gain : pairedRise n≤2*(r 3 (9*n)-2*r 3 (2*n)) := by dsimp [pairedRise]; omega
  have raw := (Erdos142SubThreshold.multiples (k:=3) (by decide) 2 n).trans
    ((Nat.mul_le_mul_left 2 enough).trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Q gain)))
  have form : (r 3 (2*n):ℝ)≤4*(Q:ℝ)*(r 3 (9*n)-2*(r 3 (2*n):ℝ)) := by
    have diff : 2*r 3 (2*n)≤r 3 (9*n) := by omega
    exact_mod_cast (by nlinarith only [raw,Nat.sub_add_cancel diff] : r 3 (2*n)≤4*Q*(r 3 (9*n)-2*r 3 (2*n)))
  have final := mul_le_mul_of_nonneg_left form ep.le
  nlinarith only [final,congrArg (fun z : ℝ => z*(r 3 (9*n)-2*(r 3 (2*n):ℝ))) prod]

private def fourChart : Layout := ⟨![0,1,2,3,4,4,3,4,0],![0,1,2,3,4,26,36,37,44],
  ![1,1,1,1,8,5,1,3,4],48⟩

set_option maxHeartbeats 1000000 in
private theorem fourCompatible : ∀i j l,fourChart.AllCompatible i j l := by
  unfold Layout.AllCompatible Layout.CompatibleFor
  decide

/-- A nonuniformity test at exact quadrupling. A plateau at twice the
source size requires the inner four twelfths to have at most the mass of
the outer three twelfths, up to the plateau excess. Reflection gives the
corresponding constraint at the other end. -/
theorem quadrupling_profile (n : ℕ) {A : Finset ℕ} (fit : A⊆range (12*n))
    (free : ThreeAPFree (A : Set ℕ)) :
    2*A.card+mass A (3*n) (4*n)≤rothNumberNat (48*n)+mass A (9*n) (3*n) := by
  have row := fourChart.packing_all (by decide) (by decide) fourCompatible n A free
  simp only [Layout.part_mass_all] at row
  let a (i : ℕ) := mass A (i*n) n
  have cells (i w : ℕ) : mass A (i*n) (w*n)=∑j∈range w,a (i+j) := by
    rw [←sum_cell_mass]
    simp only [a,Nat.add_mul]
  simp_rw [cells] at row
  norm_num [fourChart,Fin.sum_univ_succ,sum_range_succ] at row
  have total := cells 0 12
  have all : mass A 0 (12*n)=A.card := by simp [mass,inter_eq_left.mpr fit]
  simp only [zero_mul,all] at total
  norm_num [sum_range_succ] at total
  rw [cells,cells]
  norm_num [sum_range_succ]
  omega

/-- For three independent interval charts, exclusion of all mixed progressions
requires the outer pair's midpoint interval to lie on one side of the middle
chart. Their total length is at most five ninths of their span. -/
theorem independent_three {a b c g h : ℝ} (ga : a≤g) (gb : b≤g) (hb : b≤h) (hc : c≤h)
    (crossing : a+g+b≤h ∨ b+h+c≤g) :
    9*(a+b+c)≤5*(a+g+b+h+c) := by
  rcases crossing with left|right <;> linarith

/-- Appending any number of later independent intervals preserves the
five-ninths bound, since each requires a gap at least its own width. -/
theorem independent_append {a b c g h : ℝ} (ga : a≤g) (gb : b≤g) (hb : b≤h) (hc : c≤h)
    (crossing : a+g+b≤h ∨ b+h+c≤g) (extras : List (ℝ×ℝ))
    (room : ∀t∈extras, 0≤t.1 ∧ t.1≤t.2) :
    9*(a+b+c+(extras.map Prod.fst).sum)≤
      5*(a+g+b+h+c+(extras.map (fun t => t.2+t.1)).sum) := by
  have old := independent_three ga gb hb hc crossing
  induction extras with
  | nil => simpa using old
  | cons t rest ih =>
    obtain ⟨pos,le⟩ := room t (by simp)
    have earlier := ih (fun x hx => room x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons]
    linarith

end Erdos142TernaryPlateaus
