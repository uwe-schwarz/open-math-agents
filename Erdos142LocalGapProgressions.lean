import Erdos142GeneralUpper
import Erdos142DensityCells

/-! # Approximating progressions within a fraction of each immediate successor gap -/

namespace Erdos142LocalGapProgressions

open Finset Erdos142General Erdos142DensityCells

/-- The two sites are consecutive in the original finite set. -/
def Next (S : Finset ℕ) (a b : ℕ) : Prop :=
  a∈S ∧ b∈S ∧ a<b ∧ ∀ z∈S, a<z → b≤z

/-- Each term is allowed less than one H-th of its own successor gap in error. -/
def Witness (S : Finset ℕ) (k H : ℕ) : Prop :=
  ∃ x d : ℕ, 0<d ∧ ∀ j<k, ∃ a b : ℕ,
    Next S a b ∧ a≤x+j*d ∧ H*(x+j*d-a)<b-a ∧ b-a≤d

private theorem bracket {S : Finset ℕ} {x l r : ℕ}
    (hl : l∈S) (hr : r∈S) (lx : l≤x) (xr : x<r) :
    ∃ a b : ℕ, Next S a b ∧ l≤a ∧ a≤x ∧ x<b ∧ b≤r := by
  classical
  let lower := S.filter (·≤x)
  let upper := S.filter (x<·)
  have lm : l∈lower := mem_filter.mpr ⟨hl,lx⟩
  have rm : r∈upper := mem_filter.mpr ⟨hr,xr⟩
  let a := lower.max' ⟨l,lm⟩
  let b := upper.min' ⟨r,rm⟩
  have al : a∈lower := max'_mem ..
  have bu : b∈upper := min'_mem ..
  obtain ⟨ha,ax⟩ := mem_filter.mp al
  obtain ⟨hb,xb⟩ := mem_filter.mp bu
  refine ⟨a,b,⟨ha,hb,by omega,?_⟩,le_max' _ _ lm,ax,xb,min'_le _ _ rm⟩
  intro z hz az
  by_cases zx : z≤x
  · have za : z≤a := le_max' lower z (mem_filter.mpr ⟨hz,zx⟩)
    omega
  · exact min'_le upper z (mem_filter.mpr ⟨hz,by omega⟩)

private theorem sep {S : Finset ℕ} {a b c e z : ℕ}
    (h₁ : Next S a b) (h₂ : Next S c e)
    (az : a≤z) (zb : z<b) (cz : c≤z) (ze : z<e) : a=c := by
  rcases lt_trichotomy a c with lt|eq|gt
  · exact False.elim ((h₁.2.2.2 c h₂.1 lt).not_gt (by omega))
  · exact eq
  · exact False.elim ((h₂.2.2.2 a h₁.1 gt).not_gt (by omega))

/-- More than q cap numbers of marked sites force a step divisible by q. -/
private theorem stride {k q B u : ℕ} {T : Finset ℕ} (hq : 0<q)
    (fit : T ⊆ Ico u (u+q*B)) (large : q*r k B<T.card) :
    ∃ x d : ℕ, q≤d ∧ ∀ j<k, x+j*d∈T := by
  classical
  let F (b : ℕ) := T.filter (fun x => (x-u)%q=b)
  have sz : T.card=∑ b∈range q, (F b).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_range.mpr (Nat.mod_lt _ hq))
  obtain ⟨b,hb,big⟩ : ∃ b∈range q, r k B<(F b).card := by
    by_contra! small
    have := sum_le_sum small
    rw [←sz] at this
    simpa using (show ¬ T.card≤q*r k B from Nat.not_le.mpr large) (by simpa using this)
  let row := (F b).image (fun x => (x-u)/q)
  have eq {x : ℕ} (hx : x∈F b) : u+b+q*((x-u)/q)=x := by
    obtain ⟨m,mod⟩ := mem_filter.mp hx
    have lo := (mem_Ico.mp (fit m)).1
    have z := Nat.mod_add_div (x-u) q
    omega
  have same : row.card=(F b).card := by
    apply card_image_of_injOn
    intro x hx y hy h
    change (x-u)/q=(y-u)/q at h
    have ex := eq hx
    have ey := eq hy
    rw [h] at ex
    omega
  have inside : row⊆range B := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨lo,hi⟩ := mem_Ico.mp (fit (mem_filter.mp hx).1)
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.mul_comm]; omega))
  have bad : ¬APFree k row := by
    intro fr
    have := le_r inside fr
    omega
  unfold APFree at bad
  push Not at bad
  obtain ⟨v,d,ts,pos⟩ := bad
  refine ⟨u+b+q*v,q*d,by simpa using Nat.mul_le_mul_left q (show 1≤d by omega),?_⟩
  intro j hj
  obtain ⟨x,hx,ex⟩ := mem_image.mp (ts j hj)
  change (x-u)/q=v+j*d at ex
  have z := eq hx
  rw [ex] at z
  have y : u+b+q*v+j*(q*d)=x := by rw [←z]; ring
  exact y ▸ (mem_filter.mp hx).1


/-- Every occupied run of B equal-width bins has a progression approximated
inside the immediate successor gaps of the original set. -/
theorem occupied {k B H w u : ℕ} {S : Finset ℕ} (hw : 0<w) (hH : 0<H)
    (large : 3*H*r k B<B-2)
    (bins : ∀ j<B, ∃ z∈S, u+j*w≤z ∧ z<u+(j+1)*w) : Witness S k H := by
  classical
  let M := (B-2)*w
  let x (i : Fin M) := u+w+i.val
  have br (i : Fin M) : ∃ a b : ℕ,
      Next S a b ∧ u≤a ∧ a≤x i ∧ x i<b ∧ b-a≤3*w := by
    let j := i.val/w
    have jb : j<B-2 := (Nat.div_lt_iff_lt_mul hw).mpr i.isLt
    obtain ⟨l,ls,ll,lu⟩ := bins j (by omega)
    obtain ⟨r,rs,rl,ru⟩ := bins (j+2) (by omega)
    have jd := Nat.mod_add_div i.val w
    have jr := Nat.mod_lt i.val hw
    change i.val%w+w*j=i.val at jd
    rw [Nat.mul_comm w j] at jd
    simp only [Nat.add_mul,Nat.one_mul] at lu rl ru
    obtain ⟨a,b,ab,la,ax,xb,be⟩ := bracket ls rs (x:=x i)
      (by dsimp [x]; omega) (by dsimp [x]; omega)
    exact ⟨a,b,ab,by omega,ax,xb,by omega⟩
  choose a b ab ua ax xb span using br
  let mark (i : Fin M) := a i+(x i-a i)/H
  let T := univ.image mark
  have mk (i : Fin M) : a i≤mark i ∧ mark i<b i ∧ H*(mark i-a i)<b i-a i := by
    have rem := Nat.mod_add_div (x i-a i) H
    have bound := Nat.div_le_self (x i-a i) H
    have := ax i
    have := xb i
    dsimp [mark]
    simp only [Nat.add_sub_cancel_left]
    refine ⟨Nat.le_add_right ..,?_,?_⟩
    · exact (Nat.add_le_add_left bound _).trans_lt (by omega)
    · omega
  have total : M≤T.card*H := by
    let enc (i : Fin M) : T × Fin H :=
      (⟨mark i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩,
        ⟨(x i-a i)%H,Nat.mod_lt _ hH⟩)
    have inj : Function.Injective enc := by
      intro i j eq
      have hm : mark i=mark j := congrArg (fun p : T×Fin H => p.1.val) eq
      have hr : (x i-a i)%H=(x j-a j)%H := congrArg (fun p : T×Fin H => p.2.val) eq
      have mi := mk i
      have mj := mk j
      have same := sep (ab i) (ab j) mi.1 mi.2.1 (hm ▸ mj.1) (hm ▸ mj.2.1)
      have quot : (x i-a i)/H=(x j-a j)/H := by
        dsimp [mark] at hm
        omega
      have ei := Nat.mod_add_div (x i-a i) H
      have ej := Nat.mod_add_div (x j-a j) H
      rw [hr,quot] at ei
      have xi := ax i
      have xj := ax j
      dsimp [x] at xi xj ei ej
      exact Fin.ext (by omega)
    simpa using Fintype.card_le_of_injective enc inj
  have fit : T⊆Ico u (u+3*w*B) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    have h1 := ua i
    have h2 := mk i
    have h3 := ax i
    have h4 := Nat.div_le_self (x i-a i) H
    have hi := i.isLt
    change i.val < (B-2)*w at hi
    have bound := Nat.mul_le_mul_right w (show B-2+1≤B by omega)
    rw [Nat.succ_mul] at bound
    have bound' : B*w≤3*w*B := by nlinarith
    apply mem_Ico.mpr
    dsimp [mark,x] at *
    omega
  have big : (3*w)*r k B<T.card := by
    have mul := Nat.mul_lt_mul_of_pos_right large hw
    change (B-2)*w≤T.card*H at total
    by_contra! small
    have hs := Nat.mul_le_mul_right H small
    nlinarith
  obtain ⟨z,d,qd,terms⟩ := stride (q:=3*w) (by omega) fit big
  refine ⟨z,d,by omega,?_⟩
  intro j hj
  obtain ⟨i,_,eq⟩ := mem_image.mp (terms j hj)
  have good := mk i
  rw [eq] at good
  exact ⟨a i,b i,ab i,good.1,good.2.2,(span i).trans qd⟩


/-- Without the pattern, at most B−1 children at every depth are occupied. -/
theorem tree {k H B : ℕ} (hH : 0<H) (large : 3*H*r k B<B-2)
    (h : ℕ) (S : Finset ℕ) (none : ¬Witness S k H) (u : ℕ) :
    mass S u (B^h) ≤ (B-1)^h := by
  classical
  induction h generalizing u with
  | zero => simpa using mass_le_width S u 1
  | succ h ih =>
    let w := B^h
    have hB : 0<B := by omega
    have hw : 0<w := pow_pos hB _
    have empty : ∃ j<B, mass S (u+j*w) w=0 := by
      by_contra! every
      apply none
      apply occupied hw hH large (u:=u)
      intro j hj
      obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero (every j hj))
      obtain ⟨zs,zm⟩ := mem_inter.mp hz
      simpa only [Nat.succ_mul,Nat.add_assoc] using
        (show ∃ z∈S, u+j*w≤z ∧ z<(u+j*w)+w from ⟨z,zs,mem_Ico.mp zm⟩)
    obtain ⟨j,hj,hz⟩ := empty
    have inR := mem_range.mpr hj
    have he := add_sum_erase (range B) (fun i => mass S (u+i*w) w) inR
    rw [hz,zero_add,sum_cell_mass] at he
    have bound : (∑ i∈(range B).erase j, mass S (u+i*w) w) ≤
        ∑ _i∈(range B).erase j, (B-1)^h := sum_le_sum (fun i _ => ih _)
    rw [sum_const,card_erase_of_mem inR,card_range,nsmul_eq_mul] at bound
    rw [he] at bound
    simpa [pow_succ',w] using bound

/-- A fixed base works at every depth, for the actual order of the original
finite set. This gives the exponent log(B−1)/log(B) strictly below one. -/
theorem geometric {k H : ℕ} (hk : 3≤k) (hH : 0<H) :
    ∃ B : ℕ, 4≤B ∧ ∀ (h u : ℕ) (S : Finset ℕ),
      (B-1)^h < mass S u (B^h) → Witness S k H := by
  let B := max (max 5 (6*H)) (ack (4*k+1) (k+6*H))
  have base : 5≤B := (le_max_left 5 (6*H)).trans (le_max_left ..)
  have hi : ack (4*k+1) (k+1)≤B :=
    (ack_mono_right _ (by omega : k+1≤k+6*H)).trans (le_max_right ..)
  have sz := inverseDensityLevel_mul_lt hk hi
  have lb : 6*H ≤ inverseDensityLevel k B := by
    apply Nat.le_findGreatest
    · exact (le_max_right 5 (6*H)).trans (le_max_left ..)
    · exact le_max_right ..
  have prod := Nat.mul_le_mul_right (r k B) lb
  have small : 3*H*r k B<B-2 := by nlinarith [Nat.sub_add_cancel (show 2≤B by omega)]
  refine ⟨B,by omega,?_⟩
  intro h u S many
  by_contra no
  exact (tree hH small h S no u).not_gt many

end Erdos142LocalGapProgressions
