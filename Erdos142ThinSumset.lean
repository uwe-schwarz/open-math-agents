import Mathlib.Tactic

/-! # Arithmetic progressions in a weighted sum of two copies of a set

A popular value of the weighted sum gives a difference set inside a
translate of the sumset. Pigeonholing tuples gives a common positive
difference whose first several multiples occur in this difference set.
-/

namespace Erdos142ThinSumset

open Finset

private def box (n : ℕ) : Finset ℤ := Icc (-(n : ℤ)) n

private theorem card_box (n : ℕ) : (box n).card = 2*n+1 := by
  rw [box,Int.card_Icc]
  omega

private theorem abs_mem {n : ℕ} {x : ℤ} (h : |x| ≤ (n : ℤ)) : x ∈ box n :=
  mem_Icc.mpr (abs_le.mp h)

private theorem bounded_mul {x N : ℕ} (u : ℤ) (hx : x<N) :
    |u*(x : ℤ)| ≤ (u.natAbs*N : ℕ) := by
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤x),Nat.cast_mul,Int.natCast_natAbs]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hx.le) (abs_nonneg u)

/-- The differences between two integer words realize all the requested
multiples simultaneously. The differencing step can have either orientation. -/
theorem difference_multiples (C : Finset ℤ) (R s : ℕ) (sub : C ⊆ Icc (-(R : ℤ)) R)
    (large : (2*((s+2)*R)+1)^s < C.card^(s+1)) :
    ∃ h : ℤ, 0<h ∧ ∀ j : Fin (s+1), ∃ a∈C, ∃ b∈C,
      a-b=((j.val:ℤ)+1)*h := by
  classical
  let words := Fintype.piFinset (fun _ : Fin (s+1) => C)
  let keys := Fintype.piFinset (fun _ : Fin s => box ((s+2)*R))
  let key (w : Fin (s+1) → ℤ) (i : Fin s) := w i.succ-((i.val:ℤ)+2)*w 0
  have maps {w : Fin (s+1) → ℤ} (hw : w∈words) : key w∈keys := by
    have bound (i : Fin (s+1)) := abs_le.mpr (mem_Icc.mp (sub (Fintype.mem_piFinset.mp hw i)))
    apply Fintype.mem_piFinset.mpr
    intro i
    apply abs_mem
    have ilt : (i.val:ℤ)+2≤s+1 := by have := i.isLt; omega
    calc
      |key w i| ≤ |w i.succ|+|((i.val:ℤ)+2)*w 0| := abs_sub ..
      _ ≤ (R:ℤ)+((s:ℤ)+1)*R := by
        rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ (i.val:ℤ)+2)]
        gcongr
        · exact bound _
        · exact bound _
      _ = ↑((s+2)*R) := by push_cast; ring
  have count : keys.card < words.card := by
    simpa [keys,words,Fintype.card_piFinset_const,card_box] using large
  obtain ⟨X,hX,Y,hY,ne,same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to count
    (f:=key) (fun _ hw => maps hw)
  have dif (j : Fin (s+1)) : X j-Y j = ((j.val:ℤ)+1)*(X 0-Y 0) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · have e := congrFun same i
      change X i.succ-((i.val:ℤ)+2)*X 0=Y i.succ-((i.val:ℤ)+2)*Y 0 at e
      simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
      linarith
  have nz : X 0 ≠ Y 0 := by
    intro eq
    apply ne
    funext j
    have hj := dif j
    rw [eq,sub_self,mul_zero] at hj
    omega
  rcases lt_or_gt_of_ne nz with lt|gt
  · refine ⟨Y 0-X 0,by omega,fun j => ⟨Y j,Fintype.mem_piFinset.mp hY j,
      X j,Fintype.mem_piFinset.mp hX j,?_⟩⟩
    linarith [dif j]
  · exact ⟨X 0-Y 0,by omega,fun j => ⟨X j,Fintype.mem_piFinset.mp hX j,
      Y j,Fintype.mem_piFinset.mp hY j,dif j⟩⟩

/-- An explicit threshold for an increasing progression in uS+vS, valid for
either sign of each nonzero coefficient. All size hypotheses are natural powers. -/
theorem progression (S : Finset ℕ) {k N : ℕ} (hk : 3≤k) (sub : S⊆range N)
    {u v : ℤ} (hu : u≠0) (hv : v≠0)
    (large : (2*(u.natAbs+v.natAbs)*N+1)^(k/2) *
      (2*(k/2+1)*u.natAbs*N+1)^(k/2-1) < S.card^(2*(k/2))) :
    ∃ a h : ℤ, 0<h ∧ ∀ t : Fin k, ∃ x∈S, ∃ y∈S,
      u*x+v*y=a+(t.val:ℤ)*h := by
  classical
  let B := (u.natAbs+v.natAbs)*N
  let R := u.natAbs*N
  let value (w : ℕ×ℕ) : ℤ := u*w.1+v*w.2
  let F (a : ℤ) := (S ×ˢ S).filter (fun w => value w=a)
  have rangeValue (w : ℕ×ℕ) (hw : w∈S ×ˢ S) : value w∈box B := by
    obtain ⟨hx,hy⟩ := mem_product.mp hw
    apply abs_mem
    calc
      |value w| ≤ |u*(w.1:ℤ)|+|v*(w.2:ℤ)| := abs_add_le ..
      _ ≤ (u.natAbs*N:ℕ)+(v.natAbs*N:ℕ) := add_le_add
        (bounded_mul u (mem_range.mp (sub hx))) (bounded_mul v (mem_range.mp (sub hy)))
      _ = (B:ℤ) := by simp [B,Nat.add_mul]
  have all : (S ×ˢ S).card = ∑ a∈box B,(F a).card := card_eq_sum_card_fiberwise rangeValue
  obtain ⟨center,_,best⟩ := (box B).exists_max_image (fun b=>(F b).card)
    (show (box B).Nonempty from ⟨0,abs_mem (by simp)⟩)
  have pop : S.card^2 ≤ (2*B+1)*(F center).card := by
    rw [pow_two,←card_product,all]
    exact (sum_le_sum best).trans_eq (by simp [card_box])
  let C := (F center).image (fun w => u*w.1)
  have rep (z : ℤ) (hz : z∈C) : ∃ x∈S, ∃ y∈S, u*x=z ∧ u*x+v*y=center := by
    obtain ⟨w,hw,ew⟩ := mem_image.mp hz
    obtain ⟨xy,sum⟩ := mem_filter.mp hw
    exact ⟨w.1,(mem_product.mp xy).1,w.2,(mem_product.mp xy).2,ew,sum⟩
  have cc : C.card=(F center).card := by
    apply card_image_of_injOn
    intro w hw z hz eq
    have same1 : (w.1:ℤ)=z.1 := mul_left_cancel₀ hu eq
    have v1 := (mem_filter.mp hw).2
    have v2 := (mem_filter.mp hz).2
    change u*w.1+v*w.2=center at v1
    change u*z.1+v*z.2=center at v2
    have same2 : (w.2:ℤ)=z.2 := mul_left_cancel₀ hv (by rw [same1] at v1; linarith)
    exact Prod.ext (by exact_mod_cast same1) (by exact_mod_cast same2)
  rw [←cc] at pop
  have bounded : C⊆box R := by
    intro z hz
    obtain ⟨x,hx,_,_,rfl,_⟩ := rep z hz
    exact abs_mem (bounded_mul u (mem_range.mp (sub hx)))
  obtain ⟨s,hs⟩ : ∃ s : ℕ, k/2=s+1 := ⟨k/2-1,by omega⟩
  have powbound := Nat.pow_le_pow_left pop (s+1)
  rw [←pow_mul,mul_pow] at powbound
  have larg' : (2*B+1)^(s+1)*(2*((s+2)*R)+1)^s<S.card^(2*(s+1)) := by
    simpa [hs,B,R,Nat.mul_assoc,Nat.add_assoc] using large
  have needed : (2*((s+2)*R)+1)^s<C.card^(s+1) := by
    by_contra! h
    exact (Nat.not_lt_of_ge (powbound.trans (Nat.mul_le_mul_left _ h))) larg'
  obtain ⟨h,hpos,diffs⟩ := difference_multiples C R s bounded needed
  have stock (z w : ℤ) (hz : z∈C) (hw : w∈C) : ∃ x∈S, ∃ y∈S, u*x+v*y=center+(z-w) := by
    obtain ⟨x,hx,_,_,ex,_⟩ := rep z hz
    obtain ⟨x',_,y,hy,ex',ey⟩ := rep w hw
    exact ⟨x,hx,y,hy,by linarith⟩
  refine ⟨center-((s:ℤ)+1)*h,h,hpos,?_⟩
  intro t
  rcases lt_trichotomy t.val (s+1) with lt|eq|gt
  · let j : Fin (s+1) := ⟨s-t.val,by omega⟩
    obtain ⟨z,hz,w,hw,diff⟩ := diffs j
    obtain ⟨x,hx,y,hy,e⟩ := stock w z hw hz
    have ind : (j.val:ℤ)+1=(s:ℤ)+1-t.val := by dsimp [j]; omega
    rw [ind] at diff
    exact ⟨x,hx,y,hy,by linarith⟩
  · obtain ⟨z,hz,_,_,_⟩ := diffs 0
    obtain ⟨x,hx,y,hy,_,e⟩ := rep z hz
    have ind : (t.val:ℤ)=s+1 := by exact_mod_cast eq
    exact ⟨x,hx,y,hy,by rw [ind]; linarith⟩
  · let j : Fin (s+1) := ⟨t.val-(s+1)-1,by have := t.isLt; omega⟩
    obtain ⟨z,hz,w,hw,diff⟩ := diffs j
    obtain ⟨x,hx,y,hy,e⟩ := stock z w hz hw
    have ind : (j.val:ℤ)+1=t.val-((s:ℤ)+1) := by dsimp [j]; omega
    rw [ind] at diff
    exact ⟨x,hx,y,hy,by linarith⟩

/-- Uniform polynomial threshold for bounded nonzero coefficients. -/
theorem uniform (k : ℕ) (hk : 3≤k) :
    ∃ e C : ℕ, 0<e ∧ 0<C ∧ ∀ (N : ℕ) (S : Finset ℕ), S⊆range N →
      C*(N+1)^(e-1)<S.card^e →
      ∀ u v : ℤ, u≠0 → v≠0 → u.natAbs≤k → v.natAbs≤k →
      ∃ a h : ℤ, 0<h ∧ ∀ t : Fin k, ∃ x∈S, ∃ y∈S,
        u*x+v*y=a+(t.val:ℤ)*h := by
  let m := k/2
  let D := 4*(k+1)^2+1
  have mp : 0<m := by dsimp [m]; omega
  have mk : m≤k := Nat.div_le_self ..
  refine ⟨2*m,D^(2*m-1),by omega,pow_pos (by dsimp [D]; positivity) _,?_⟩
  intro N S sub large u v hu hv ku kv
  apply progression S hk sub hu hv
  have coef1 : 2*(u.natAbs+v.natAbs)≤D := by
    have := Nat.add_le_add ku kv
    dsimp [D]; nlinarith
  have coef2 : 2*(m+1)*u.natAbs≤D := by
    calc
      _ ≤ 2*(k+1)*k := by gcongr
      _ ≤ D := by dsimp [D]; nlinarith
  have bound {l : ℕ} (hl : l≤D) : l*N+1 ≤ D*(N+1) := by
    have := Nat.mul_le_mul_right N hl
    have dp : 0<D := by dsimp [D]; positivity
    rw [Nat.mul_succ]; omega
  have first := Nat.pow_le_pow_left (bound coef1) m
  have second := Nat.pow_le_pow_left (bound coef2) (m-1)
  have joint := Nat.mul_le_mul first second
  rw [←pow_add,show m+(m-1)=2*m-1 by omega,mul_pow] at joint
  exact joint.trans_lt large

end Erdos142ThinSumset
