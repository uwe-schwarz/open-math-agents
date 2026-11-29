import Erdos142FourMask
import Erdos142FlexibleRadix
import Erdos142OuterPolynomial

/-! Simultaneous rectification of four-term windows in coprime residue coordinates.
Fixing one tag count makes the integer folded digits affine along the whole progression. -/

namespace Erdos142RectifiedOrbit

open Finset Polynomial Erdos142FourMask Erdos142FlexibleRadix Erdos142PolynomialShell

def flag (p y : ℕ) : ℕ := if 3*(y%p)<p then 0 else 1

noncomputable def readout (p y : ℕ) : ℝ := (y%p:ℕ)/(p:ℝ)

def digit (p y : ℕ) : ℕ := 2*(y%p)-p*flag p y

private theorem readout_eq {p : ℕ} (hp : 0<p) (y : ℕ) :
    readout p y = (y:ℝ)/p - ((y/p:ℕ):ℝ) := by
  have hh : (y%p:ℕ)+(p:ℝ)*(y/p:ℕ)=y := by exact_mod_cast Nat.mod_add_div y p
  dsimp [readout]
  field_simp
  linarith

theorem flag_cast {p : ℕ} (hp : 0<p) (y : ℕ) :
    (flag p y:ℝ)=tag (readout p y) := by
  have he : readout p y < 1/3 ↔ 3*(y%p)<p := by
    dsimp [readout]
    rw [div_lt_div_iff₀ (by exact_mod_cast hp) (by norm_num)]
    norm_cast
    omega
  simp only [flag,tag,he]
  split <;> norm_num

theorem digit_cast {p y : ℕ} (hp : 0<p) (hy : Mem (readout p y)) :
    (digit p y : ℝ)=2*(p:ℝ)*fold (readout p y) := by
  have tagEq := flag_cast hp y
  have lower : p*flag p y ≤ 2*(y%p) := by
    rcases hy with hl|hh
    · have ht : tag (readout p y)=0 := by simp only [tag,hl.2,ite_true]
      rw [ht] at tagEq
      have hflag : flag p y=0 := by exact_mod_cast tagEq
      simp [hflag]
    · have hfrac := hh.1
      change 5/9 ≤ ((y%p:ℕ):ℝ)/p at hfrac
      rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hp)] at hfrac
      have h : p ≤ 2*(y%p) := by exact_mod_cast (show (p:ℝ)≤2*(y%p:ℕ) by linarith)
      have hf : flag p y ≤ 1 := by unfold flag; split <;> omega
      exact (Nat.mul_le_mul_left _ hf).trans (by simpa using h)
  simp only [digit,Nat.cast_sub lower,Nat.cast_mul,Nat.cast_ofNat,tagEq,Erdos142FourMask.fold,readout]
  field_simp

private theorem carry {p : ℕ} (hp : 0<p) (a d j : ℕ) :
    ∃ u : ℤ, readout p (a+j*d)+readout p (a+(j+2)*d)-2*readout p (a+(j+1)*d)=u := by
  refine ⟨2*((a+(j+1)*d)/p:ℕ)-((a+j*d)/p:ℕ)-((a+(j+2)*d)/p:ℕ),?_⟩
  simp only [readout_eq hp,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  push_cast
  ring

theorem abstract_rigidity {k n : ℕ} (hk : 3≤k) (x : ℕ → Fin n → ℕ)
    (v : ℕ → ℕ) {S : Finset ℕ} (hS : Admits k 2 0 S) (hm : ∀ j<k, v j∈S)
    (lng : ∀ j, j+2<k → ∀ i, x j i+x (j+2) i=x (j+1) i+x (j+1) i)
    (t K : ℕ) (offset : ∀ j<k, (∑ i,(x j i)^2)+K=t+v j) : x 2=x 0 := by
  classical
  let P (i : Fin n) : ℝ[X] := C (x 0 i:ℝ)+X*C ((x 1 i:ℝ)-x 0 i)
  have lin (j) (hj : j<k) (i) : (P i).eval (j:ℝ)=(x j i:ℝ) := by
    simpa [P] using (Erdos142OuterPolynomial.affine_digits x lng j hj i).symm
  have deg (i) : (P i).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_mul_le.trans (by rw [natDegree_X,natDegree_C])
  have level (j) (hj : j<k) : (∑ i,(x j i:ℝ)^2)+(K:ℝ)=t+v j := by
    exact_mod_cast offset j hj
  have hfit : Fits k 2 0 (fun j => (v j:ℝ)) := by
    apply energy_fit (D:=1) (s:=0) (by decide) P (fun _ => 0) deg (by simp) v ((K:ℝ)-t)
    intro j hj
    simp only [trajectory,eval_zero,mul_zero,add_zero,lin _ hj]
    linarith [level j hj]
  have fl : ∀ j<k, v j=v 0 := hS _ hfit hm
  have hpoly := ordinary_sphere (D:=1) (k:=k) (by omega) P deg
    (∑ i, (x 0 i:ℝ)^2) (fun j hj => by
      simp only [lin j hj]
      have h₁ := level j hj
      rw [fl j hj] at h₁
      linarith [level 0 (by omega)])
  ext i
  have he : (x 2 i:ℝ)=x 0 i := by
    rw [← lin 2 (by omega),← lin 0 (by omega)]
    conv_lhs => rw [hpoly i]
    conv_rhs => rw [hpoly i]
    simp
  exact_mod_cast he

/-- The exceptional high-low-low-high four-word cannot overlap another
permitted four-word on either side. All four-windows in five or more
consecutive readings therefore have ordinary affine folds. -/
theorem long_window {k : ℕ} (hk : 5≤k) (x : ℕ → ℝ) (hx : ∀ j<k, Mem (x j))
    (hc : ∀ j, j+2<k → ∃ e : ℤ, x j+x (j+2)-2*x (j+1)=e) (j : ℕ) (hj : j+3<k) :
    fold (x j)+fold (x (j+2))=2*fold (x (j+1)) ∧
      fold (x (j+1))+fold (x (j+3))=2*fold (x (j+2)) ∧
      tag (x j)=tag (x (j+2)) ∧ tag (x (j+1))=tag (x (j+3)) := by
  have classifyAt (l : ℕ) (hl : l+3<k) := classify (hx l (by omega)) (hx (l+1) (by omega))
    (hx (l+2) (by omega)) (hx (l+3) hl) (hc l (by omega)).choose_spec
      (hc (l+1) (by omega)).choose_spec
  rcases classifyAt j hj with good | ⟨ha,hb,hc',hd⟩
  · exact good
  · exfalso
    by_cases next : j+4<k
    · rcases classifyAt (j+1) next with ⟨_,_,eq,_⟩ | ⟨eq,_,_,_⟩
      · linarith only [hb,hd,eq]
      · linarith only [hb,eq]
    · cases j with
      | zero => omega
      | succ l =>
        rcases classifyAt l (by omega) with ⟨_,_,_,eq⟩ | ⟨_,eq,_,_⟩
        · linarith only [ha,hc',eq]
        · linarith only [ha,eq]

/-- A progression in one tag-count class whose energies lie in a translate
of a quadratic-free set has coincident first and third residues at every modulus. -/
theorem residue_collapse_of_tag_or_length {k n : ℕ} (hk : 4≤k) (p : Fin n → ℕ) (hp : ∀ i, 0<p i)
    (a d t K H : ℕ) (v : ℕ → ℕ) {S : Finset ℕ} (hS : Admits k 2 0 S)
    (hm : ∀ j<k, v j∈S) (mask : ∀ j<k, ∀ i, Mem (readout (p i) (a+j*d)))
    (count : (∀ j<k, ∑ i, flag (p i) (a+j*d)=H) ∨ 5≤k)
    (offset : ∀ j<k, (∑ i,(digit (p i) (a+j*d))^2)+K=t+v j) :
    ∀ i, (a+2*d)%(p i)=a%(p i) := by
  classical
  let u (j : ℕ) (i : Fin n) := readout (p i) (a+j*d)
  have block (j) (hj : j+3<k) (i : Fin n) :
      fold (u j i)+fold (u (j+2) i)=2*fold (u (j+1) i) ∧
      fold (u (j+1) i)+fold (u (j+3) i)=2*fold (u (j+2) i) ∧
      tag (u j i)=tag (u (j+2) i) ∧ tag (u (j+1) i)=tag (u (j+3) i) := by
    rcases count with count|long
    case inr =>
      exact long_window long (fun j => u j i) (fun l hl => mask l hl i)
        (fun l _ => carry (hp i) a d l) j hj
    have tags (j) (hj : j<k) : ∑ i, tag (u j i)=(H:ℝ) := by
      simp only [u,← flag_cast (hp _)]
      exact_mod_cast count j hj
    have hyp (l : Fin n) := carry (hp l) a d j
    have hyp' (l : Fin n) := carry (hp l) a d (j+1)
    let delta (l : Fin n) := tag (u j l)+tag (u (j+3) l)-tag (u (j+1) l)-tag (u (j+2) l)
    have nonneg (l : Fin n) : 0≤delta l := tag_gap
      (mask _ (by omega) l) (mask _ (by omega) l) (mask _ (by omega) l) (mask _ hj l)
      (hyp l).choose_spec (hyp' l).choose_spec
    have sum0 : ∑ l,delta l=0 := by
      simp only [delta,sum_sub_distrib,sum_add_distrib,tags _ (by omega : j<k),
        tags _ hj,tags _ (by omega : j+1<k),tags _ (by omega : j+2<k)]
      ring
    have he := (sum_eq_zero_iff_of_nonneg (fun l _ => nonneg l)).mp sum0 i (mem_univ _)
    exact affine_of_tag_gap_zero (mask _ (by omega) _) (mask _ (by omega) _)
      (mask _ (by omega) _) (mask _ hj _) (hyp i).choose_spec (hyp' i).choose_spec he
  have affine (j) (hj : j+2<k) (i : Fin n) :
      fold (u j i)+fold (u (j+2) i)=2*fold (u (j+1) i) := by
    by_cases h : j+3<k
    · exact (block j h i).1
    · cases j with
      | zero => omega
      | succ l => exact (block l hj i).2.1
  let x (j : ℕ) (i : Fin n) := digit (p i) (a+j*d)
  have dx (j) (hj : j<k) (i) : (x j i:ℝ)=2*(p i:ℝ)*fold (u j i) :=
    digit_cast (hp i) (mask j hj i)
  have eqx := abstract_rigidity (by omega : 3≤k) x v hS hm (fun j hj i => by
    have he : (x j i:ℝ)+x (j+2) i=x (j+1) i+x (j+1) i := by
      rw [dx j (by omega),dx (j+2) hj,dx (j+1) (by omega)]
      linear_combination 2*(p i:ℝ)*(affine j hj i)
    exact_mod_cast he) t K offset
  intro i
  have he : (x 2 i:ℝ)=x 0 i := by rw [eqx]
  rw [dx 2 (by omega),dx 0 (by omega)] at he
  have hp' : 0<(p i:ℝ) := by exact_mod_cast hp i
  have hg : fold (u 2 i)=fold (u 0 i) := by
    exact mul_left_cancel₀ (by positivity : 2*(p i:ℝ)≠0) he
  have ht := (block 0 (by omega) i).2.2.1
  simp only [Erdos142FourMask.fold,ht] at hg
  have hread : u 2 i=u 0 i := by linarith
  dsimp [u,readout] at hread
  simp only [zero_mul,add_zero] at hread
  have h := (div_left_inj₀ hp'.ne').mp hread
  exact_mod_cast h

/-- A progression in one tag-count class whose energies lie in a translate
of a quadratic-free set has coincident first and third residues at every modulus. -/
theorem residue_collapse {k n : ℕ} (hk : 4≤k) (p : Fin n → ℕ) (hp : ∀ i, 0<p i)
    (a d t K H : ℕ) (v : ℕ → ℕ) {S : Finset ℕ} (hS : Admits k 2 0 S)
    (hm : ∀ j<k, v j∈S) (mask : ∀ j<k, ∀ i, Mem (readout (p i) (a+j*d)))
    (count : ∀ j<k, ∑ i, flag (p i) (a+j*d)=H)
    (offset : ∀ j<k, (∑ i,(digit (p i) (a+j*d))^2)+K=t+v j) :
    ∀ i, (a+2*d)%(p i)=a%(p i) :=
  residue_collapse_of_tag_or_length hk p hp a d t K H v hS hm mask (Or.inl count) offset

end Erdos142RectifiedOrbit
