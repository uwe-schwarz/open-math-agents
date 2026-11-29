import Erdos142FoldGrid
import Erdos142StripWitness
import Erdos142SyncPacking

/-! Finite-grid certificates for rectifying two-band masks on the real circle. -/

noncomputable section
namespace Erdos142FoldBridge
open Set Erdos142SyncPacking

def bands (q a b c : ℕ) : Set ℝ :=
  Ico 0 ((a:ℝ)/q) ∪ Ico ((b:ℝ)/q) ((c:ℝ)/q)

structure Geometry (q a b c : ℕ) : Prop where
  pos : 0<q
  low : 2*a≤q
  high : q≤2*b
  ordered : b≤c
  bounded : c≤q

theorem measurable_bands (q a b c : ℕ) : MeasurableSet (bands q a b c) :=
  measurableSet_Ico.union measurableSet_Ico

theorem bands_subset {q a b c : ℕ} (G : Geometry q a b c) : bands q a b c ⊆ Ico 0 1 := by
  have hq : (0:ℝ)<q := by exact_mod_cast G.pos
  have h1 : (a:ℝ)/q≤1 := (div_le_one hq).mpr (by exact_mod_cast (show a≤q by have := G.low; omega))
  have h2 : (c:ℝ)/q≤1 := (div_le_one hq).mpr (by exact_mod_cast G.bounded)
  rintro x (⟨hl,hr⟩|⟨hl,hr⟩)
  · exact ⟨hl,hr.trans_le h1⟩
  · exact ⟨le_trans (by positivity) hl,hr.trans_le h2⟩

open MeasureTheory in
theorem volume_bands {q a b c : ℕ} (G : Geometry q a b c) :
    volume.real (bands q a b c) = ((a:ℝ)+(c:ℝ)-b)/q := by
  have hq : (0:ℝ)<q := by exact_mod_cast G.pos
  have hab : (a:ℝ)/q≤(b:ℝ)/q :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show a≤b by have := G.low; have := G.high; omega)) hq.le
  have hbc : (b:ℝ)/q≤(c:ℝ)/q := div_le_div_of_nonneg_right (by exact_mod_cast G.ordered) hq.le
  have hd : Disjoint (Ico (0:ℝ) ((a:ℝ)/q)) (Ico ((b:ℝ)/q) ((c:ℝ)/q)) := by
    rw [Set.disjoint_left]; intro x hx hy; exact (hx.2.trans_le hab).not_ge hy.1
  rw [bands,measureReal_union hd measurableSet_Ico (by simp [Real.volume_Ico])
    (by simp [Real.volume_Ico]),Real.volume_real_Ico_of_le (by positivity),Real.volume_real_Ico_of_le hbc]
  ring

private def low (b : ℕ) (h : Bool) : ℤ := if h then b else 0
private def high (a c : ℕ) (h : Bool) : ℤ := if h then c else a
private def tag (h : Bool) : ℤ := if h then 1 else 0

private theorem real_row {q a b c : ℕ} (G : Geometry q a b c) (t : ℝ)
    (hit : Int.fract t ∈ bands q a b c) :
    ∃ h : Bool,
      ((q:ℤ)*⌊t⌋ + low b h : ℤ) ≤ (q:ℝ)*t ∧
      (q:ℝ)*t < ((q:ℤ)*⌊t⌋ + high a c h : ℤ) ∧
      Int.fract (2*t) = 2*t-((2*⌊t⌋ + tag h : ℤ):ℝ) := by
  have hq : (0:ℝ)<q := by exact_mod_cast G.pos
  have ha : 2*(a:ℝ)≤q := by exact_mod_cast G.low
  have hb : (q:ℝ)≤2*b := by exact_mod_cast G.high
  have hc : (c:ℝ)≤q := by exact_mod_cast G.bounded
  rcases hit with H|H
  · obtain ⟨hl,hr⟩ := H
    have H₁ := (lt_div_iff₀ hq).mp hr
    have fs := Int.fract_nonneg t
    have neg : Int.fract t < 1/2 := by
      by_contra! hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) hq.le]
    have ff : ⌊2*t⌋ = 2*⌊t⌋ := Int.floor_eq_iff.mpr (by
      push_cast; simp only [Int.fract] at fs neg; constructor <;> linarith)
    refine ⟨false,?_,?_,?_⟩
    · simp only [low,Bool.false_eq_true,ite_false,add_zero,Int.cast_mul,Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (Int.floor_le _) hq.le
    · simp only [Int.fract] at H₁
      simp [high]; nlinarith
    · simp [Int.fract,ff,tag]
  · obtain ⟨hl,hr⟩ := H
    have H₁ := (div_le_iff₀ hq).mp hl
    have H₂ := (lt_div_iff₀ hq).mp hr
    have fs := Int.fract_lt_one t
    have pos : 1/2 ≤ Int.fract t := by
      by_contra! hn
      nlinarith [mul_pos (sub_pos.mpr hn) hq]
    have ff : ⌊2*t⌋ = 2*⌊t⌋+1 := Int.floor_eq_iff.mpr (by
      push_cast; simp only [Int.fract] at fs pos; constructor <;> linarith)
    refine ⟨true,?_,?_,?_⟩
    · simp only [Int.fract] at H₁
      simp [low]; nlinarith
    · simp only [Int.fract] at H₂
      simp [high]; nlinarith
    · simp [Int.fract,ff,tag]

private theorem mod_split {n t r m : ℤ} (h : n=r+m*t) (hl : 0≤r) (hr : r < m) :
    n%m=r := by rw [h,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hl hr]

private theorem grid_row {q a b c : ℕ} (G : Geometry q a b c) (v : ℕ) (hv : 0<v)
    (n : ℕ) (w : ℤ) (h : Bool)
    (hl : (v:ℤ)*((q:ℤ)*w+low b h) ≤ n)
    (hr : (n:ℤ)<(v:ℤ)*((q:ℤ)*w+high a c h)) :
    let m := q*v
    (n%m<a*v ∨ b*v≤n%m ∧ n%m<c*v) ∧
    (((2*(n%m))%m : ℕ) : ℤ) = 2*(n:ℤ)-(m:ℤ)*(2*w+tag h) := by
  let m := q*v
  let r : ℤ := (n:ℤ)-(m:ℤ)*w
  have ha : 2*(a:ℤ)*v≤(m:ℤ) := by exact_mod_cast Nat.mul_le_mul_right v G.low
  have hb : (m:ℤ)≤2*(b:ℤ)*v := by exact_mod_cast Nat.mul_le_mul_right v G.high
  have hc : (c:ℤ)*v≤(m:ℤ) := by exact_mod_cast Nat.mul_le_mul_right v G.bounded
  have bounds : low b h*v ≤ r ∧ r < high a c h*v := by
    dsimp [r,m]; push_cast; constructor <;> nlinarith
  have pos : 0≤r ∧ r<(m:ℤ) := by
    cases h <;> simp only [low,high, Bool.false_eq_true,ite_false,ite_true,zero_mul] at bounds
    · constructor <;> nlinarith [Int.mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg v)]
    · constructor <;> nlinarith [Int.mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg v)]
  have base : ((n%m:ℕ):ℤ)=r := by
    rw [Int.natCast_mod]; exact mod_split (t:=w) (by dsimp [r]; ring) pos.1 pos.2
  have fold : 0≤2*r-(m:ℤ)*tag h ∧ 2*r-(m:ℤ)*tag h<(m:ℤ) := by
    cases h <;> simp [low,high,tag] at bounds ⊢ <;> constructor <;> nlinarith [pos.1,pos.2]
  have folded : (((2*(n%m))%m:ℕ):ℤ)=2*r-(m:ℤ)*tag h := by
    rw [Int.natCast_mod,Int.natCast_mul,base]; norm_num only [Nat.cast_ofNat]
    exact mod_split (t:=tag h) (by ring) fold.1 fold.2
  change (n%m<a*v ∨ b*v≤n%m ∧ n%m<c*v) ∧ _ = 2*(n:ℤ)-(m:ℤ)*(2*w+tag h)
  constructor
  · cases h
    · left; exact_mod_cast (show ((n%m:ℕ):ℤ)<(a:ℤ)*(v:ℤ) by simpa [base,high] using bounds.2)
    · right
      have H : (b:ℤ)*v ≤ ((n%m:ℕ):ℤ) ∧ ((n%m:ℕ):ℤ)<(c:ℤ)*v := by
        simpa [base,low,high] using bounds
      exact_mod_cast H
  · rw [folded]; dsimp [r]; ring


private theorem target {k : ℕ} (hk : 2≤k) (s : ℕ→ℤ)
    (h : ∀ j, j+2<k → s j+s (j+2)=2*s (j+1)) :
    ∀ j<k, s j = s 0+(j:ℤ)*(s 1-s 0) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rcases j with _|⟨_|t⟩
    · simp
    · simp
    · have eq := h t hj
      rw [ih t (by omega) (by omega),ih (t+1) (by omega) (by omega)] at eq
      push_cast at *
      linarith

theorem rectifies {L q a b c : ℕ} (hL : 2≤L) (G : Geometry q a b c)
    (cert : Erdos142FoldGrid.Certificate L q a b c) : Rectifies (bands q a b c) 2 L := by
  classical
  intro x d hits
  let X := Int.fract x
  let D := Int.fract d
  let T (j : ℕ) : ℝ := X+(j:ℝ)*D
  have phases (j : ℕ) : Int.fract (T j) = Int.fract (x+(j:ℝ)*d) := by
    apply Int.fract_eq_fract.mpr
    refine ⟨-(⌊x⌋+(j:ℤ)*⌊d⌋),?_⟩
    simp only [T,X,D,Int.fract,Int.cast_neg,Int.cast_add,Int.cast_mul,Int.cast_natCast]; ring
  have rows (j : Fin L) := real_row G (T j.val) (phases j.val ▸ hits j.val j.isLt)
  choose flags hs using rows
  let H (j : ℕ) := if hj : j<L then flags ⟨j,hj⟩ else false
  let W (j : ℕ) := ⌊T j⌋
  let S (j : ℕ) : ℤ := 2*W j+tag (H j)
  let l (j : Fin L) : ℤ := (q:ℤ)*W j.val+low b (H j.val)
  let u (j : Fin L) : ℤ := (q:ℤ)*W j.val+high a c (H j.val)
  have rr (j : Fin L) : (l j:ℝ)≤(q:ℝ)*T j.val ∧ (q:ℝ)*T j.val<(u j:ℝ) ∧
      Int.fract (2*T j.val)=2*T j.val-(S j.val:ℝ) := by
    simpa [l,u,S,W,H,j.isLt] using hs j
  have hq : (0:ℝ)<q := by exact_mod_cast G.pos
  have box (y : ℝ) : 0≤(q:ℝ)*Int.fract y ∧ (q:ℝ)*Int.fract y<q :=
    ⟨mul_nonneg hq.le (Int.fract_nonneg _),mul_lt_of_lt_one_right hq (Int.fract_lt_one _)⟩
  obtain ⟨v,hv,A,hA,B,hB,strip⟩ := (Erdos142StripWitness.feasible_iff_grid hL q l u).mp
    ⟨(q:ℝ)*X,(q:ℝ)*D,box x,box d,fun j => by
      rw [show (q:ℝ)*X+(j.val:ℝ)*((q:ℝ)*D)=q*T j.val by dsimp [T]; ring]
      exact ⟨(rr j).1,(rr j).2.1⟩⟩
  let m := q*v
  let Y (j : ℕ) := (2*((A+j*B)%m))%m
  have gr (j : ℕ) (hj : j<L) :
      (((A+j*B)%m<a*v) ∨ b*v≤(A+j*B)%m ∧ (A+j*B)%m<c*v) ∧
      (Y j:ℤ)=2*((A:ℤ)+(j:ℤ)*B)-(m:ℤ)*S j := by
    obtain ⟨hl,hr⟩ := strip ⟨j,hj⟩
    simpa only [Y,m,Nat.cast_add,Nat.cast_mul,S] using
      grid_row G v (Finset.mem_Icc.mp hv).1 (A+j*B) (W j) (H j)
        (by push_cast; exact hl) (by push_cast; exact hr)
  have curv := cert v A B (Finset.mem_Icc.mp hv).1 (Finset.mem_Icc.mp hv).2
    (Finset.mem_range.mp hA) (Finset.mem_range.mp hB) (fun j hj => (gr j hj).1)
  have hm : (m:ℤ)≠0 := by
    have hm' : 0 < m := Nat.mul_pos G.pos (Finset.mem_Icc.mp hv).1
    exact_mod_cast hm'.ne'
  have hslope := target hL S (by
    intro j hj
    have eq : (Y j:ℤ)+(Y (j+2):ℤ)=2*(Y (j+1):ℤ) := by exact_mod_cast curv j hj
    rw [(gr j (by omega)).2,(gr (j+2) hj).2,(gr (j+1) (by omega)).2] at eq
    push_cast at eq
    apply (mul_left_cancel₀ hm : (m:ℤ)*_=(m:ℤ)*_ → _)
    linarith only [eq])
  refine ⟨2*⌊d⌋+S 1-S 0,?_⟩
  intro j hj
  have fold (i : ℕ) (hi : i<L) : Int.fract (2*Int.fract (x+(i:ℝ)*d)) =
      2*T i-(S i:ℝ) := by
    rw [← phases i,← Nat.cast_ofNat (R:=ℝ) (n:=2),Erdos142Synchronizer.fract_fold]
    exact (rr ⟨i,hi⟩).2.2
  have init := fold 0 (by omega)
  simp only [Nat.cast_zero,zero_mul,add_zero] at init
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2),Erdos142Synchronizer.fract_fold] at init
  norm_num only [Nat.cast_ofNat] at *
  rw [fold j hj,init,hslope j hj]
  simp only [T,D,Int.fract,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_zero,zero_mul,add_zero]
  ring

end Erdos142FoldBridge
