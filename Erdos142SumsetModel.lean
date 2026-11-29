import Erdos142GeneralPacking

/-! Compress a finite set into an interval controlled by its sumset,
while reflecting all three-point midpoint equalities on a large subset. -/
namespace Erdos142SumsetModel
open Finset Erdos142General
open scoped Pointwise

def short (P t : ℕ) : Finset (ZMod P) :=
  ((range (2*t+1)).image (fun x : ℕ => (x : ZMod P))) ∪
    ((range (2*t+1)).image (fun x : ℕ => -(x : ZMod P)))

theorem short_card (P t : ℕ) : (short P t).card ≤ 4*t+2 := by
  unfold short
  refine (card_union_le _ _).trans ?_
  have a := card_image_le (s:=range (2*t+1)) (f:=fun x : ℕ => (x : ZMod P))
  have b := card_image_le (s:=range (2*t+1)) (f:=fun x : ℕ => -(x : ZMod P))
  simp only [card_range] at a b
  omega

theorem rounded {P t : ℕ} [NeZero P] (ht : 0<t) (u : ZMod P)
    {x y z : ℕ} (h : (u*x).val/t + (u*z).val/t = 2*((u*y).val/t)) :
    u*((↑(x+z:ℕ):ZMod P) - (↑(2*y:ℕ):ZMod P)) ∈ short P t := by
  let a := (u*x).val
  let b := (u*y).val
  let c := (u*z).val
  change a/t+c/t=2*(b/t) at h
  have ha := Nat.div_add_mod a t
  have hb := Nat.div_add_mod b t
  have hc := Nat.div_add_mod c t
  have he : t*(a/t)+t*(c/t)=2*(t*(b/t)) := by
    rw [←Nat.mul_add,h]; ring
  have ha' := Nat.mod_lt a ht
  have hb' := Nat.mod_lt b ht
  have hc' := Nat.mod_lt c ht
  have e : u*((↑(x+z:ℕ):ZMod P) - (↑(2*y:ℕ):ZMod P)) =
      ↑(a+c:ℕ) - ↑(2*b:ℕ) := by
    simp only [a,b,c,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val]
    ring
  rw [e]
  by_cases hl : 2*b≤a+c
  · apply mem_union_left
    apply mem_image.mpr
    exact ⟨a+c-2*b,mem_range.mpr (by omega),Nat.cast_sub hl⟩
  · apply mem_union_right
    apply mem_image.mpr
    refine ⟨2*b-(a+c),mem_range.mpr (by omega),?_⟩
    rw [Nat.cast_sub (by omega : a+c≤2*b),neg_sub]

/-- A large subset admits an injection into an interval of length 32 times
its original sumset size. Every midpoint equality in its image lifts. -/
theorem compress (A : Finset ℕ) : ∃ B ⊆ A, ∃ g : ℕ→ℕ,
    A.card ≤ 2*B.card ∧ (∀ x∈B, g x < 32*(A+A).card) ∧
    Set.InjOn g (↑B) ∧ ∀ x∈B, ∀ y∈B, ∀ z∈B,
      g x+g z=2*g y → x+z=2*y := by
  classical
  by_cases empty : A=∅
  · subst A
    exact ⟨∅,by simp,fun _ => 0,by simp,by simp,by simp,by simp⟩
  let S := A+A
  let m := S.card
  have hA := nonempty_iff_ne_empty.mpr empty
  have hm : 0<m := by
    obtain ⟨x,hx⟩ := hA
    exact card_pos.mpr ⟨x+x,add_mem_add hx hx⟩
  obtain ⟨P,large,hP⟩ := Nat.exists_infinite_primes (max (16*m) (2*A.sup id+1))
  let _ : Fact P.Prime := ⟨hP⟩
  have hP₁ : 16*m≤P := by omega
  have hP₂ : 2*A.sup id<P := by omega
  let t := P/(16*m)
  have ht : 0<t := Nat.div_pos hP₁ (by omega)
  have htp : t*(16*m)≤P := Nat.div_mul_le_self .. 
  have hpt : P≤(32*m)*t := by
    have hmod := Nat.mod_lt P (by omega : 0<16*m)
    have hdiv := Nat.div_add_mod P (16*m)
    change 16*m*t+P%(16*m)=P at hdiv
    have := Nat.mul_le_mul_left (16*m) ht
    nlinarith
  let C := short P t
  let bad (y : ℕ) := (S.erase (2*y)).biUnion
    (fun s => C.image (fun w => w / ((s:ZMod P)-(↑(2*y:ℕ):ZMod P))))
  have few (y : ℕ) : 2*(bad y).card≤P := by
    have count : (bad y).card ≤ m*C.card := calc
      _ ≤ ∑s ∈ S.erase (2*y), (C.image
          (fun w => w / ((s:ZMod P)-(↑(2*y:ℕ):ZMod P)))).card := card_biUnion_le
      _ ≤ ∑_s ∈ S.erase (2*y), C.card := sum_le_sum (fun _ _ => card_image_le)
      _ ≤ ∑_s ∈ S, C.card := sum_le_sum_of_subset (erase_subset ..)
      _ = _ := by simp [m]
    have c : C.card≤4*t+2 := short_card .. 
    have cost := Nat.mul_le_mul_left m c
    have guard := Nat.mul_le_mul_left m ht
    nlinarith
  let D (u : ZMod P) := A.filter (fun y => u∈bad y)
  have total : 2*(∑u : ZMod P,(D u).card)≤A.card*P := calc
    _ = 2*(∑y∈A, (bad y).card) := by
      congr 1
      calc
        _ = ∑u : ZMod P, ∑y∈A, if u∈bad y then 1 else 0 := by simp [D]
        _ = ∑y∈A, ∑u : ZMod P, if u∈bad y then 1 else 0 := sum_comm
        _ = _ := by simp
    _ ≤ ∑_y∈A, P := by rw [mul_sum]; exact sum_le_sum (fun y _ => few y)
    _ = _ := by simp
  obtain ⟨u,_,minimal⟩ := univ.exists_min_image (fun u : ZMod P => (D u).card) univ_nonempty
  have cheap : 2*(D u).card≤A.card := by
    have e := sum_le_sum (s:=(univ : Finset (ZMod P))) minimal
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at e
    apply Nat.le_of_mul_le_mul_right _ hP.pos
    nlinarith [Nat.mul_le_mul_left 2 e]
  let B := A \ D u
  let g (x : ℕ) := (u*x).val/t
  have reflect (x : ℕ) (hx : x∈B) (y : ℕ) (hy : y∈B) (z : ℕ) (hz : z∈B)
      (h : g x+g z=2*g y) : x+z=2*y := by
    by_contra ne
    have hxA := (mem_sdiff.mp hx).1
    have hyA := (mem_sdiff.mp hy).1
    have hzA := (mem_sdiff.mp hz).1
    have low (a : ℕ) (h : a∈A) : a≤A.sup id := le_sup (f:=id) h
    have nzero : (↑(x+z:ℕ):ZMod P) - (↑(2*y:ℕ):ZMod P) ≠ 0 := by
      intro e
      apply ne
      have e' := congrArg ZMod.val (sub_eq_zero.mp e)
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (show x+z<P by
        have := low x hxA; have := low z hzA; omega),Nat.mod_eq_of_lt
        (show 2*y<P by have := low y hyA; omega)] using e'
    have e : u∈bad y := by
      apply mem_biUnion.mpr
      refine ⟨x+z,mem_erase.mpr ⟨ne,add_mem_add hxA hzA⟩,?_⟩
      exact mem_image.mpr ⟨_,rounded ht u h,mul_div_cancel_right₀ u nzero⟩
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hyA,e⟩)
  have split := card_sdiff_of_subset (filter_subset (fun y => u∈bad y) A)
  change B.card=A.card-(D u).card at split
  refine ⟨B,sdiff_subset,g,by omega,?_,?_,reflect⟩
  · intro x _
    exact (Nat.div_lt_iff_lt_mul ht).mpr ((u*x).val_lt.trans_le hpt)
  · intro x hx y hy e
    have := reflect x hx y hy y hy (by rw [e]; omega)
    omega

/-- A midpoint-preserving finite sequence in a cap has zero initial slope,
including when its values start in decreasing order. -/
theorem first_equal {k : ℕ} (hk : 2≤k) {B : Finset ℕ} (free : APFree k B)
    (x : ℕ→ℕ) (hx : ∀ j<k, x j∈B)
    (eqn : ∀ j, j+2<k → x j+x (j+2)=2*x (j+1)) : x 0=x 1 := by
  let v := (x 1:ℤ)-(x 0:ℤ)
  have formula (j : ℕ) (hj : j<k) : (x j:ℤ)=(x 0:ℤ)+(j:ℤ)*v := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _|j
      · simp
      rcases j with _|j
      · simp [v]
      have u : (x j:ℤ)+(x (j+2):ℤ)=2*(x (j+1):ℤ) := by exact_mod_cast eqn j hj
      rw [ih j (by omega) (by omega),ih (j+1) (by omega) (by omega)] at u
      push_cast at u ⊢
      linarith
  show x 0=x 1
  by_cases h : x 0≤x 1
  · let t := x 1-x 0
    have ht : (t:ℤ)=v := Int.natCast_sub h
    have hz := free (x 0) t (fun j hj => by
      have f := formula j hj
      rw [←ht] at f
      have e : x j=x 0+j*t := by exact_mod_cast f
      exact e ▸ hx j hj)
    omega
  · let t := x 0-x 1
    let e := k-1
    have ht : (t:ℤ)= -v := by rw [Int.natCast_sub (by omega : x 1≤x 0)]; unfold v; ring
    have hz := free (x e) t (fun j hj => by
      have fj := formula (e-j) (by dsimp [e]; omega)
      have fe := formula e (by dsimp [e]; omega)
      rw [Nat.cast_sub (by dsimp [e]; omega : j≤e)] at fj
      have hz' : (x (e-j):ℤ)=(x e:ℤ)+(j:ℤ)*(t:ℤ) := by rw [ht,fe,fj]; ring
      have equal : x (e-j)=x e+j*t := by exact_mod_cast hz'
      exact equal ▸ hx (e-j) (by dsimp [e]; omega))
    omega

/-- A midpoint-reflecting model of a progression-free set is progression-free,
including the case when the lifted progression runs in decreasing order. -/
theorem free_image {k : ℕ} (hk : 3≤k) {B : Finset ℕ} {g : ℕ→ℕ}
    (free : APFree k B) (reflect : ∀x∈B, ∀y∈B, ∀z∈B,
      g x+g z=2*g y → x+z=2*y) : APFree k (B.image g) := by
  classical
  intro a d hit
  have pre (j : ℕ) : ∃v : ℕ, j<k → v∈B ∧ g v=a+j*d := by
    by_cases hj : j<k
    · obtain ⟨v,hv,e⟩ := mem_image.mp (hit j hj)
      exact ⟨v,fun _ => ⟨hv,e⟩⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose x hx using pre
  have eqn (j : ℕ) (hj : j+2<k) : x j+x (j+2)=2*x (j+1) := by
    apply reflect _ (hx j (by omega)).1 _ (hx (j+1) (by omega)).1 _ (hx (j+2) hj).1
    rw [(hx j (by omega)).2,(hx (j+2) hj).2,(hx (j+1) (by omega)).2]
    ring
  have flat := first_equal (by omega : 2≤k) free x (fun j hj=>(hx j hj).1) eqn
  have f₀ := (hx 0 (by omega)).2
  have f₁ := (hx 1 (by omega)).2
  rw [flat] at f₀
  simp only [zero_mul,add_zero] at f₀
  simp only [one_mul] at f₁
  omega

/-- An unrestricted all-scale bound in terms of the cardinality of the sumset. -/
theorem sumset_bound {k : ℕ} (hk : 3≤k) (A : Finset ℕ) (free : APFree k A) :
    A.card ≤ 2*r k (32*(A+A).card) := by
  classical
  obtain ⟨B,sub,g,large,fit,inj,refl⟩ := compress A
  have f : APFree k B := fun a d h => free a d (fun j hj => sub (h j hj))
  have inside : B.image g ⊆ range (32*(A+A).card) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact mem_range.mpr (fit a ha)
  have bound := le_r inside (free_image hk f refl)
  rw [card_image_of_injOn inj] at bound
  exact large.trans (Nat.mul_le_mul_left 2 bound)

/-- Every portion of a progression-free set supported on a set with small
sumset obeys the same unrestricted local bound. -/
theorem localized {k : ℕ} (hk : 3≤k) (A B : Finset ℕ) (free : APFree k A) :
    (A∩B).card ≤ 2*r k (32*(B+B).card) := by
  have h := sumset_bound hk (A∩B) (fun a d hit => free a d
    (fun j hj => (mem_inter.mp (hit j hj)).1))
  have sub : (A∩B)+(A∩B) ⊆ B+B := add_subset_add inter_subset_right inter_subset_right
  exact h.trans (Nat.mul_le_mul_left 2 (r_mono k (Nat.mul_le_mul_left 32 (card_le_card sub))))

end Erdos142SumsetModel
