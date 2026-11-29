import Erdos142TiedLeaf

/-! Twelve placements give an unrestricted three-term growth estimate at
8/5. If the increment is small, each placement bounds one source cell.
These bounds allow the next placements to use shorter intervals while
retaining almost the whole mass of each original leaf. -/
namespace Erdos142LeafPeeling
open Finset Filter Erdos142Partial Erdos142LeafPacking Erdos142DensityCells

private def start (s : ℕ) : Fin 4→ℕ := ![0,6+s,18,24+s]
private def cut (s : ℕ) : Fin 4→ℕ := ![5-s,6+s,23-s,24+s]
private def stage (z : Fin 12) := z.val/4
private def target : Fin 12→ℕ := ![5,6,23,24,4,7,22,25,0,1,2,3]
private def labels (z : Fin 12) : Fin 4→Fin 4 :=
  if z.val<8 then id else if z.val=11 then ![2,1,1,2] else ![0,0,1,2]
private def destinations : Fin 12→Fin 5→ℕ :=
  ![![0,14,34,40,13],![0,14,34,40,6],![0,6,26,40,39],![0,6,26,40,32],
    ![0,16,36,43,13],![0,16,36,43,7],![0,7,27,43,40],![0,7,27,43,34],
    ![0,8,36,44,30],![0,8,34,42,29],![0,8,35,44,30],![0,10,31,42,25]]

private def layout (z : Fin 12) : Layout where
  src i := if h : i.val<4 then start (stage z) (labels z ⟨i.val,h⟩)
    else if i.val=4 then target z else start (stage z) (labels z 0)
  dst i := if h : i.val<5 then destinations z ⟨i.val,h⟩ else destinations z 0
  width i := if i.val<4 then 6-stage z else if i.val=4 then 1 else 0
  span := 48

private theorem fits : ∀z i,(layout z).dst i+(layout z).width i≤48 := by decide
private theorem apart : ∀z i j,i≠j → (layout z).dst i+(layout z).width i≤(layout z).dst j ∨
    (layout z).dst j+(layout z).width j≤(layout z).dst i := by decide

set_option maxRecDepth 65000 in
set_option maxHeartbeats 20000000 in
private theorem checked : ∀z i j k,(layout z).AllCompatible i j k := by
  unfold Layout.AllCompatible Layout.CompatibleFor
  decide

private def massAt (A : Finset ℕ) (m s : ℕ) (i : Fin 4) :=
  mass A (start s i*m) ((6-s)*m)
private def cell (A : Finset ℕ) (m j : ℕ) := mass A (j*m) m

private theorem bound (z : Fin 12) (A : Finset ℕ) (af : ThreeAPFree (A : Set ℕ)) (m b : ℕ)
    (h : ∀i,massAt A m (stage z) i≥b) :
    4*b+cell A m (target z)≤rothNumberNat (48*m) := by
  let wt (i : Fin 9) := if i.val<4 then b else if i.val=4 then cell A m (target z) else 0
  have each (i : Fin 9) : wt i≤((layout z).part m A A i).card := by
    rw [Layout.part_mass_all]
    by_cases lt : i.val<4
    · simpa [wt,layout,lt,massAt] using h (labels z ⟨i.val,lt⟩)
    · by_cases eq : i.val=4
      · simp [wt,layout,eq,cell]
      · simp [wt,lt,eq]
  have ps := (sum_le_sum (s:=univ) (fun i _=>each i)).trans
    ((layout z).packing_all (fits z) (apart z) (checked z) m A af)
  have calc' : (∑i : Fin 9,wt i)=4*b+cell A m (target z) := by
    simp [Fin.sum_univ_succ,wt]; omega
  rwa [calc'] at ps

private theorem shorten (A : Finset ℕ) (m s : ℕ) (hs : s≤1) (i : Fin 4) :
    massAt A m s i = massAt A m (s+1) i + cell A m (cut s i) := by
  have part (a w : ℕ) : mass A (a*m) ((w+1)*m)=mass A (a*m) (w*m)+mass A ((a+w)*m) m := by
    simp only [Nat.add_mul,Nat.one_mul,mass_add]
  have left (a w : ℕ) : mass A (a*m) ((w+1)*m)=mass A ((a+1)*m) (w*m)+mass A (a*m) m := by
    rw [show (w+1)*m=m+w*m by ring,mass_add,show (a+1)*m=a*m+m by ring,Nat.add_comm]
  interval_cases s <;> fin_cases i <;>
    first | exact part _ _ | exact left _ _

private theorem initial (A : Finset ℕ) (af : ThreeAPFree (A : Set ℕ)) (m : ℕ)
    (inside : A⊆range (30*m)) (i : Fin 4) :
    A.card≤massAt A m 0 i+rothNumberNat (18*m)+rothNumberNat (6*m) := by
  let a (j : Fin 4) := if j.val<2 then 0 else 18
  let b (j : Fin 4) := if j.val%2=0 then 0 else 6
  have first := crop af 0 12 18 (a i) m (by dsimp [a]; split <;> simp)
  have second := crop af (a i) 6 6 (b i) m (by dsimp [b]; split <;> simp)
  have split : ∀j : Fin 4,start 0 j=a j+b j := by decide
  have full : mass A 0 (30*m)=A.card := by simp [mass,Finset.inter_eq_left.mpr inside]
  dsimp only [massAt]
  rw [split]
  norm_num at first second ⊢
  omega

private def first (i : Fin 4) : Fin 12 := ⟨i.val,by omega⟩
private def next (i : Fin 4) : Fin 12 := ⟨4+i.val,by omega⟩
private def finalId (i : Fin 4) : Fin 12 := ⟨8+i.val,by omega⟩
private theorem fidx : ∀ i, stage (first i)=0 ∧ target (first i)=cut 0 i := by decide
private theorem nidx : ∀ i, stage (next i)=1 ∧ target (next i)=cut 1 i := by decide
private theorem tidx : ∀ i, stage (finalId i)=2 ∧ target (finalId i)=i.val := by decide

/-- Each of the four source intervals carries at least t. The four cells
charged in the first round, then the second round, and finally all cells
of the first surviving interval are bounded in terms of the one common
excess Y−4t. -/
theorem peel (A : Finset ℕ) (af : ThreeAPFree (A : Set ℕ)) (m t Y : ℕ)
    (cap : rothNumberNat (48*m)≤Y) (init : ∀i,t≤massAt A m 0 i) :
    t≤106*(Y-4*t) := by
  let u := Y-4*t
  have c0 (i : Fin 4) : 4*t+cell A m (cut 0 i)≤Y := by
    have h := (bound (first i) A af m t (by rwa [(fidx i).1])).trans cap
    rwa [(fidx i).2] at h
  have base : 4*t+u=Y := Nat.add_sub_of_le (by have := c0 0; omega)
  have rem1 (i : Fin 4) : t-u≤massAt A m 1 i := by
    have eq := shorten A m 0 (by decide) i
    change massAt A m 0 i=massAt A m 1 i+cell A m (cut 0 i) at eq
    have old := init i
    have used := c0 i
    omega
  have c1 (i : Fin 4) : cell A m (cut 1 i)≤5*u := by
    have h := (bound (next i) A af m (t-u) (by rwa [(nidx i).1])).trans cap
    rw [(nidx i).2] at h
    omega
  have rem2 (i : Fin 4) : t-6*u≤massAt A m 2 i := by
    have eq := shorten A m 1 (by decide) i
    change massAt A m 1 i=massAt A m 2 i+cell A m (cut 1 i) at eq
    have old := rem1 i
    have used := c1 i
    omega
  have c2 (i : Fin 4) : cell A m i.val≤25*u := by
    have h := (bound (finalId i) A af m (t-6*u) (by rwa [(tidx i).1])).trans cap
    rw [(tidx i).2] at h
    omega
  have h0 := c2 0; have h1 := c2 1; have h2 := c2 2; have h3 := c2 3
  have h4 := c1 0; have h5 := c0 0; have low := init 0
  change cell A m 0≤25*u at h0
  change cell A m 1≤25*u at h1
  change cell A m 2≤25*u at h2
  change cell A m 3≤25*u at h3
  change cell A m 4≤5*u at h4
  change 4*t+cell A m 5≤Y at h5
  have total := sum_cell_mass A 0 6 m
  change t≤mass A (0*m) (6*m) at low
  norm_num [sum_range_succ,cell] at total h0 h1 h2 h3 h4 h5 low
  omega

private abbrev S : ℕ := 1073741824

/-- Every length on a fixed integral grid satisfies the stated strict
multiplicative comparison. -/
theorem finite_growth (n : ℕ) :
    100001*rothNumberNat ((30*S)*n)≤100000*rothNumberNat ((48*S)*n) := by
  let m := S*n
  let R := fun i=>rothNumberNat (i*m)
  let X := R 30
  let Y := R 48
  let D := Y-X
  have y : X+D=Y := Nat.add_sub_of_le (rothNumberNat.monotone
    (Nat.mul_le_mul_right m (by decide : 30≤48)))
  have e : 262144*rothNumberNat n≤X := (Erdos142TiedLeaf.digits 18 n).trans
    (rothNumberNat.monotone (by dsimp only [X,R,m,S]; omega))
  have b := Erdos142TiedLeaf.approach (30*S) (18*S) 31 n (by decide) (by decide) (by decide)
  have add' := rothNumberNat_add_le ((18*S-1)*n) n
  have step : R 18≤R 16+31*D+rothNumberNat n := by
    have chain := add'.trans (Nat.add_le_add_right b _)
    rw [show (18*S-1)*n+n=18*S*n by dsimp [S]; omega] at chain
    norm_num [R,D,X,Y,m,S,←Nat.mul_assoc] at chain ⊢
    exact chain
  have h16 : 2*R 16≤Y := doubled 16 48 m (by decide)
  have h6 : 2*R 6≤R 18 := doubled 6 18 m (by decide)
  obtain ⟨A,sub,sz,af⟩ := rothNumberNat_spec (30*m)
  have size : A.card=X := sz
  let t := X-(R 18+R 6)
  have init (i : Fin 4) : t≤massAt A m 0 i := by
    have hi := initial A af m sub i
    change A.card≤massAt A m 0 i+R 18+R 6 at hi
    dsimp only [t]
    omega
  have paid := peel A af m t Y (le_refl _) init
  have goal : 100001*X≤100000*Y := by dsimp only [t] at paid; omega
  simpa only [X,Y,R,m,Nat.mul_assoc] using goal

private abbrev T : ℕ := 387420489

/-- Ternary digits pay for removing an interval of positive relative width
from the target. -/
theorem smaller_finite (n : ℕ) :
    200001*rothNumberNat ((30*T*S)*n)≤200000*rothNumberNat (((48*T-1)*S)*n) := by
  let m := S*n
  let X := rothNumberNat ((30*T)*m)
  let Y := rothNumberNat ((48*T-1)*m)
  let Z := rothNumberNat ((48*T)*m)
  have base : 100001*X≤100000*Z := by
    simpa only [X,Z,m,Nat.mul_assoc,Nat.mul_comm S T,Nat.mul_left_comm S T]
      using finite_growth (T*n)
  have cost : 262144*rothNumberNat m≤X := (Erdos142TiedLeaf.digits 18 m).trans
    (rothNumberNat.monotone (by dsimp [T]; omega))
  have add' := rothNumberNat_add_le ((48*T-1)*m) m
  change rothNumberNat ((48*T-1)*m+m)≤Y+rothNumberNat m at add'
  rw [show (48*T-1)*m+m=(48*T)*m by dsimp [T]; omega] at add'
  change Z≤Y+rothNumberNat m at add'
  have ans : 200001*X≤200000*Y := by omega
  simpa only [X,Y,m,Nat.mul_assoc] using ans

/-- An explicit rational dilation strictly below 8/5 has uniform
multiplicative growth at every sufficiently large interval length. -/
theorem growth :
    ∀ᶠ N : ℕ in atTop, (300001/300000 : ℝ)*rothNumberNat N≤
      rothNumberNat (18596183471*N/11622614670) := by
  have h := roth_growth_eventually (a:=(48*T-1)*S) (b:=30*T*S)
    (p:=200001) (q:=200000) (by decide) (by decide) smaller_finite
    (c:=300001/300000) (by norm_num)
  filter_upwards [h] with N hn
  rwa [show ((48*T-1)*S)*N/(30*T*S)=18596183471*N/11622614670 by dsimp [T,S]; omega] at hn

end Erdos142LeafPeeling
