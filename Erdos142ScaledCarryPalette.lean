import Mathlib.Tactic

/-! Two finite palettes for midpoint defects tested after signed reciprocal scaling.
Coordinates are quarter-cells on a circle of length twelve. The phase bands
have endpoints expressed in quarters. All cut arithmetic is integral. -/

namespace Erdos142ScaledCarryPalette

/-- Permitted heights, indexed in the source coordinate. -/
def low : List (List ℤ) := [[2],[2],[1,2],[1],[2],[2],[1],[1]]
def high : List (List ℤ) :=
  [[0,1],[0],[1],[1],[1],[],[1,2],[1],
   [0,1],[0],[1],[1],[1],[],[1],[1],
   [0],[0],[1],[1],[1],[],[1,2],[1]]

def colors (p : List (List ℤ)) (x : ℤ) : List ℤ :=
  p[(x % p.length).toNat]?.getD []

private def heights (p : List (List ℤ)) (i : ℤ) :=
  ([0,1,2] : List ℤ).filter fun e => (colors p (i-4*e)).contains e

/-- A segment in sixteenth units, with the indicated possible chart floor. -/
structure Slice where
  level : ℤ
  left : ℤ
  right : ℤ
  deriving Repr

def slices (i e H a b : ℤ) : List Slice :=
  let m := (4*i-16*e+4*H*a)/(16*H)
  [m,m+1].map fun l =>
    ⟨l,max (4*i) (16*e+16*H*l-4*H*b),
       min (4*i+4) (16*e+16*H*(l+1)-4*H*a)⟩

def forbidden (h : ℤ) (l m r : Slice) : Bool :=
  decide (l.left<l.right ∧ m.left<m.right ∧ r.left<r.right ∧
    l.left+r.left<2*m.right ∧ 2*m.left<l.right+r.right ∧
    (l.level+r.level-2*m.level)*h > |h|)

def bad (i j k u v w h a b : ℤ) : Bool :=
  (slices i u |h| a b).any fun l => (slices j v |h| a b).any fun m =>
    (slices k w |h| a b).any fun r => forbidden h l m r

def safe (p : List (List ℤ)) (a b i j : ℤ) : Bool :=
  ([-1,0,1] : List ℤ).all fun off =>
    let k := 2*j-i+off
    (heights p i).all fun u => (heights p j).all fun v => (heights p k).all fun w =>
      let h := 2*v-u-w
      h==0 || !(bad i j k u v w h a b && bad i j k u v w h (-b) (-a))

def checked (p : List (List ℤ)) (a b : ℤ) : Bool :=
  (List.range 48).all fun i => (List.range 48).all fun j => safe p a b i j

theorem sizes : (low.map List.length).sum=9 ∧ low.length=8 ∧
    (high.map List.length).sum=25 ∧ high.length=24 := by decide

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

private def row (p : List (List ℤ)) (a b : ℤ) (i : ℕ) : Bool :=
  (List.range 48).all fun j => safe p a b i j

private theorem low_row_0 : row low 0 1 0=true := by decide +kernel
private theorem low_row_1 : row low 0 1 1=true := by decide +kernel
private theorem low_row_2 : row low 0 1 2=true := by decide +kernel
private theorem low_row_3 : row low 0 1 3=true := by decide +kernel
private theorem low_row_4 : row low 0 1 4=true := by decide +kernel
private theorem low_row_5 : row low 0 1 5=true := by decide +kernel
private theorem low_row_6 : row low 0 1 6=true := by decide +kernel
private theorem low_row_7 : row low 0 1 7=true := by decide +kernel
private theorem low_row_8 : row low 0 1 8=true := by decide +kernel
private theorem low_row_9 : row low 0 1 9=true := by decide +kernel
private theorem low_row_10 : row low 0 1 10=true := by decide +kernel
private theorem low_row_11 : row low 0 1 11=true := by decide +kernel
private theorem low_row_12 : row low 0 1 12=true := by decide +kernel
private theorem low_row_13 : row low 0 1 13=true := by decide +kernel
private theorem low_row_14 : row low 0 1 14=true := by decide +kernel
private theorem low_row_15 : row low 0 1 15=true := by decide +kernel
private theorem low_row_16 : row low 0 1 16=true := by decide +kernel
private theorem low_row_17 : row low 0 1 17=true := by decide +kernel
private theorem low_row_18 : row low 0 1 18=true := by decide +kernel
private theorem low_row_19 : row low 0 1 19=true := by decide +kernel
private theorem low_row_20 : row low 0 1 20=true := by decide +kernel
private theorem low_row_21 : row low 0 1 21=true := by decide +kernel
private theorem low_row_22 : row low 0 1 22=true := by decide +kernel
private theorem low_row_23 : row low 0 1 23=true := by decide +kernel
private theorem low_row_24 : row low 0 1 24=true := by decide +kernel
private theorem low_row_25 : row low 0 1 25=true := by decide +kernel
private theorem low_row_26 : row low 0 1 26=true := by decide +kernel
private theorem low_row_27 : row low 0 1 27=true := by decide +kernel
private theorem low_row_28 : row low 0 1 28=true := by decide +kernel
private theorem low_row_29 : row low 0 1 29=true := by decide +kernel
private theorem low_row_30 : row low 0 1 30=true := by decide +kernel
private theorem low_row_31 : row low 0 1 31=true := by decide +kernel
private theorem low_row_32 : row low 0 1 32=true := by decide +kernel
private theorem low_row_33 : row low 0 1 33=true := by decide +kernel
private theorem low_row_34 : row low 0 1 34=true := by decide +kernel
private theorem low_row_35 : row low 0 1 35=true := by decide +kernel
private theorem low_row_36 : row low 0 1 36=true := by decide +kernel
private theorem low_row_37 : row low 0 1 37=true := by decide +kernel
private theorem low_row_38 : row low 0 1 38=true := by decide +kernel
private theorem low_row_39 : row low 0 1 39=true := by decide +kernel
private theorem low_row_40 : row low 0 1 40=true := by decide +kernel
private theorem low_row_41 : row low 0 1 41=true := by decide +kernel
private theorem low_row_42 : row low 0 1 42=true := by decide +kernel
private theorem low_row_43 : row low 0 1 43=true := by decide +kernel
private theorem low_row_44 : row low 0 1 44=true := by decide +kernel
private theorem low_row_45 : row low 0 1 45=true := by decide +kernel
private theorem low_row_46 : row low 0 1 46=true := by decide +kernel
private theorem low_row_47 : row low 0 1 47=true := by decide +kernel

theorem lower_quarter : checked low 0 1=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hb := List.mem_range.mp hi
  change row low 0 1 i=true
  interval_cases i
  · exact low_row_0
  · exact low_row_1
  · exact low_row_2
  · exact low_row_3
  · exact low_row_4
  · exact low_row_5
  · exact low_row_6
  · exact low_row_7
  · exact low_row_8
  · exact low_row_9
  · exact low_row_10
  · exact low_row_11
  · exact low_row_12
  · exact low_row_13
  · exact low_row_14
  · exact low_row_15
  · exact low_row_16
  · exact low_row_17
  · exact low_row_18
  · exact low_row_19
  · exact low_row_20
  · exact low_row_21
  · exact low_row_22
  · exact low_row_23
  · exact low_row_24
  · exact low_row_25
  · exact low_row_26
  · exact low_row_27
  · exact low_row_28
  · exact low_row_29
  · exact low_row_30
  · exact low_row_31
  · exact low_row_32
  · exact low_row_33
  · exact low_row_34
  · exact low_row_35
  · exact low_row_36
  · exact low_row_37
  · exact low_row_38
  · exact low_row_39
  · exact low_row_40
  · exact low_row_41
  · exact low_row_42
  · exact low_row_43
  · exact low_row_44
  · exact low_row_45
  · exact low_row_46
  · exact low_row_47

private theorem high_row_0 : row high 1 2 0=true := by decide +kernel
private theorem high_row_1 : row high 1 2 1=true := by decide +kernel
private theorem high_row_2 : row high 1 2 2=true := by decide +kernel
private theorem high_row_3 : row high 1 2 3=true := by decide +kernel
private theorem high_row_4 : row high 1 2 4=true := by decide +kernel
private theorem high_row_5 : row high 1 2 5=true := by decide +kernel
private theorem high_row_6 : row high 1 2 6=true := by decide +kernel
private theorem high_row_7 : row high 1 2 7=true := by decide +kernel
private theorem high_row_8 : row high 1 2 8=true := by decide +kernel
private theorem high_row_9 : row high 1 2 9=true := by decide +kernel
private theorem high_row_10 : row high 1 2 10=true := by decide +kernel
private theorem high_row_11 : row high 1 2 11=true := by decide +kernel
private theorem high_row_12 : row high 1 2 12=true := by decide +kernel
private theorem high_row_13 : row high 1 2 13=true := by decide +kernel
private theorem high_row_14 : row high 1 2 14=true := by decide +kernel
private theorem high_row_15 : row high 1 2 15=true := by decide +kernel
private theorem high_row_16 : row high 1 2 16=true := by decide +kernel
private theorem high_row_17 : row high 1 2 17=true := by decide +kernel
private theorem high_row_18 : row high 1 2 18=true := by decide +kernel
private theorem high_row_19 : row high 1 2 19=true := by decide +kernel
private theorem high_row_20 : row high 1 2 20=true := by decide +kernel
private theorem high_row_21 : row high 1 2 21=true := by decide +kernel
private theorem high_row_22 : row high 1 2 22=true := by decide +kernel
private theorem high_row_23 : row high 1 2 23=true := by decide +kernel
private theorem high_row_24 : row high 1 2 24=true := by decide +kernel
private theorem high_row_25 : row high 1 2 25=true := by decide +kernel
private theorem high_row_26 : row high 1 2 26=true := by decide +kernel
private theorem high_row_27 : row high 1 2 27=true := by decide +kernel
private theorem high_row_28 : row high 1 2 28=true := by decide +kernel
private theorem high_row_29 : row high 1 2 29=true := by decide +kernel
private theorem high_row_30 : row high 1 2 30=true := by decide +kernel
private theorem high_row_31 : row high 1 2 31=true := by decide +kernel
private theorem high_row_32 : row high 1 2 32=true := by decide +kernel
private theorem high_row_33 : row high 1 2 33=true := by decide +kernel
private theorem high_row_34 : row high 1 2 34=true := by decide +kernel
private theorem high_row_35 : row high 1 2 35=true := by decide +kernel
private theorem high_row_36 : row high 1 2 36=true := by decide +kernel
private theorem high_row_37 : row high 1 2 37=true := by decide +kernel
private theorem high_row_38 : row high 1 2 38=true := by decide +kernel
private theorem high_row_39 : row high 1 2 39=true := by decide +kernel
private theorem high_row_40 : row high 1 2 40=true := by decide +kernel
private theorem high_row_41 : row high 1 2 41=true := by decide +kernel
private theorem high_row_42 : row high 1 2 42=true := by decide +kernel
private theorem high_row_43 : row high 1 2 43=true := by decide +kernel
private theorem high_row_44 : row high 1 2 44=true := by decide +kernel
private theorem high_row_45 : row high 1 2 45=true := by decide +kernel
private theorem high_row_46 : row high 1 2 46=true := by decide +kernel
private theorem high_row_47 : row high 1 2 47=true := by decide +kernel

theorem upper_quarter : checked high 1 2=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hb := List.mem_range.mp hi
  change row high 1 2 i=true
  interval_cases i
  · exact high_row_0
  · exact high_row_1
  · exact high_row_2
  · exact high_row_3
  · exact high_row_4
  · exact high_row_5
  · exact high_row_6
  · exact high_row_7
  · exact high_row_8
  · exact high_row_9
  · exact high_row_10
  · exact high_row_11
  · exact high_row_12
  · exact high_row_13
  · exact high_row_14
  · exact high_row_15
  · exact high_row_16
  · exact high_row_17
  · exact high_row_18
  · exact high_row_19
  · exact high_row_20
  · exact high_row_21
  · exact high_row_22
  · exact high_row_23
  · exact high_row_24
  · exact high_row_25
  · exact high_row_26
  · exact high_row_27
  · exact high_row_28
  · exact high_row_29
  · exact high_row_30
  · exact high_row_31
  · exact high_row_32
  · exact high_row_33
  · exact high_row_34
  · exact high_row_35
  · exact high_row_36
  · exact high_row_37
  · exact high_row_38
  · exact high_row_39
  · exact high_row_40
  · exact high_row_41
  · exact high_row_42
  · exact high_row_43
  · exact high_row_44
  · exact high_row_45
  · exact high_row_46
  · exact high_row_47

end Erdos142ScaledCarryPalette
