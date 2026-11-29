import Erdos142TorusGrid

/-! Affine charts for a modification of the Elsholtz–Hunter–Proske–Sauermann torus block. -/

noncomputable section

namespace Erdos142Torus

abbrev Point := ℝ × ℝ

def A : Point := (1, 2/5)
def D : Point := (1 / 2, 9/10)
def C : Point := (1, 9/10)
def a : ℝ := 1 / 8
def gap : ℝ := a / 10000

def primary (p : Point) : ℝ := p.1 + p.2
def u (c p : Point) : ℝ := c.1 - p.1
def v (c p : Point) : ℝ := primary c - primary p
def w (c p : Point) : ℝ := 5 / 4 * u c p + v c p

def Old (p : Point) : Prop :=
  (1 / 2 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 ∧
      13/20 < primary p ∧ primary p ≤ 23/20) ∨
  (1 / 2 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 / 2 ∧
      23/20 ≤ primary p ∧ primary p ≤ 7/5) ∨
  (0 ≤ p.1 ∧ p.1 < 1 / 2 ∧ 1 / 2 ≤ p.2 ∧ p.2 < 1 ∧
      23/20 ≤ primary p ∧ primary p ≤ 7/5 ∧ 3 / 2 ≤ 2 * p.1 + p.2)

def Collar (c p : Point) : Prop := 0 ≤ u c p ∧ 0 ≤ v c p ∧ w c p < a + gap
def Kept (p : Point) : Prop := Old p ∧ ¬Collar A p ∧ ¬Collar D p
def Patch (c p : Point) : Prop := 0 < u c p ∧ 0 < v c p ∧ w c p < a
/-- Equal horizontal spacings for the supporting affine functions. -/
def meshSize : ℕ := 10000
instance : Nonempty (Fin meshSize) := ⟨⟨0,by decide⟩⟩
def layerSlope (i : Fin meshSize) : ℝ := Grid.slope meshSize a (1/10) i
def layerScale (i : Fin meshSize) : ℝ := Grid.scale meshSize 1000000 i
def layerMargin : ℝ := 1/100000

def Window (c p : Point) : Prop := ∃ j : Fin meshSize,
  layerMargin < a-layerSlope j*u c p-v c p ∧
    2*a < layerSlope j*(1/10+u c p-v c p)

def Trimmed (p : Point) : Prop := Patch C p ∧ Window C p
def New (p : Point) : Prop := Patch A p ∨ Patch D p ∨ Trimmed p

def Mid (x y z : Point) : Prop :=
  ∃ i j : ℤ, x.1 + z.1 = 2 * y.1 + i ∧ x.2 + z.2 = 2 * y.2 + j

def eps : ℝ := 1 / 100000000

def OldE (p : Point) : Prop :=
  (1 / 2 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 ∧
      13/20 < primary p ∧ primary p ≤ 23/20) ∨
  (1 / 2 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 / 2 ∧
      23/20 + eps ≤ primary p ∧ primary p ≤ 7/5) ∨
  (0 ≤ p.1 ∧ p.1 < 1 / 2 ∧ 1 / 2 ≤ p.2 ∧ p.2 < 1 ∧
      23/20 + eps ≤ primary p ∧ primary p ≤ 7/5 ∧ 3 / 2 + eps ≤ 2 * p.1 + p.2)

end Erdos142Torus
