import Erdos142ResonantColumns

/-! # Inserting an empty arc in a cyclic cap

For each source middle there are two families of obstructing seam positions.
Within each orientation these intervals are nested. Only the maximum length
in each orientation enters the cost of transferring the cap.
-/

namespace Erdos142CircularSeams
open Finset Erdos142General.Periodic
open scoped Classical Pointwise

/-- Maximal length of a seam interval supported by two arms in the same direction. -/
noncomputable def span (d t : ℕ) (hasArm : ℕ → Prop) : ℕ := by
  classical
  exact ((range d).filter (fun u => d+t-u<d ∧ hasArm u ∧ hasArm (d+t-u))).sup
    (fun u => d-max u (d+t-u))

theorem span_ge {d t u v : ℕ} {hasArm : ℕ → Prop} (hu : u<d) (hv : v<d)
    (total : u+v=d+t) (hit : hasArm u) (hit' : hasArm v) :
    d-max u v ≤ span d t hasArm := by
  classical
  have eq : d+t-u=v := by omega
  unfold span
  simpa only [eq] using (le_sup (f:=fun u => d-max u (d+t-u))
    (mem_filter.mpr ⟨mem_range.mpr hu,by rw [eq]; exact ⟨hv,hit,hit'⟩⟩) :
    d-max u (d+t-u) ≤ _)

theorem span_gt_iff {d t r : ℕ} (hasArm : ℕ → Prop) :
    r<span d t hasArm ↔ ∃u v : ℕ, u+v=d+t ∧ hasArm u ∧ hasArm v ∧ r+u<d ∧ r+v<d := by
  classical
  unfold span
  rw [Finset.lt_sup_iff]
  constructor
  · rintro ⟨u,hu,hr⟩
    obtain ⟨hu, hv, one,two⟩ := mem_filter.mp hu
    have bound := mem_range.mp hu
    exact ⟨u,d+t-u,by omega,one,two,by omega,by omega⟩
  · rintro ⟨u,v,tot,one,two,pu,pv⟩
    have eq : d+t-u=v := by omega
    exact ⟨u,mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [eq]; exact ⟨by omega,one,two⟩⟩,
      by rw [eq]; omega⟩

noncomputable def forward {d : ℕ} (A : Finset (ZMod d)) (t : ℕ) (y : ZMod d) :=
  span d t (fun u => y+(u:ZMod d)∈A)

noncomputable def backward {d : ℕ} (A : Finset (ZMod d)) (t : ℕ) (y : ZMod d) :=
  span d t (fun u => y-(u:ZMod d)∈A)

/-- These source middles can remain after the gap is put immediately before b. -/
noncomputable def keep {d : ℕ} (A : Finset (ZMod d)) (t : ℕ) (b : ZMod d) := by
  classical
  exact A.filter (fun y => forward A t y ≤ (y-b).val ∧ backward A t y ≤ d-1-(y-b).val)

theorem raw {m x y z : ℕ} (_hm : 0<m) (hx : x<m) (hy : y<m) (hz : z<m)
    (eq : (x:ZMod m)+(z:ZMod m)=2*(y:ZMod m)) :
    x+z=2*y ∨ x+z=2*y+m ∨ 2*y=x+z+m := by
  have same : (x+z)%m=(2*y)%m := (ZMod.natCast_eq_natCast_iff' ..).mp (by push_cast; exact eq)
  have reduce (a : ℕ) (ha : a<2*m) : a%m = if a<m then a else a-m := by
    split_ifs with small
    · exact Nat.mod_eq_of_lt small
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [reduce _ (by omega),reduce _ (by omega)] at same
  split_ifs at same <;> omega

/-- Inside a rotated cap, a retained middle forces an ordinary midpoint equality
whenever its two endpoints give a midpoint equality modulo the larger period. -/
theorem rectify_middle {d t x y z : ℕ} [NeZero d] (A : Finset (ZMod d))
    (b : ZMod d) (hx : x<d) (hy : y<d) (hz : z<d) (one : b+x∈A) (last : b+z∈A)
    (mid : b+y∈keep A t b) (eq : (x:ZMod (d+t))+(z:ZMod (d+t))=2*(y:ZMod (d+t))) :
    x+z=2*y := by
  classical
  have hd := NeZero.pos d
  have guard := (mem_filter.mp mid).2
  change forward A t (b+y) ≤ ((b+y)-b).val ∧ backward A t (b+y) ≤ d-1-((b+y)-b).val at guard
  rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hy] at guard
  rcases raw (by omega) (by omega) (by omega) (by omega) eq with h|h|h
  · exact h
  · have hxy : y+(x-y)=x := by omega
    have hzy : y+(z-y)=z := by omega
    have east := span_ge (d:=d) (hasArm:=fun u => b+(y:ZMod d)+(u:ZMod d)∈A)
      (u:=x-y) (v:=z-y) (t:=t) (by omega) (by omega) (by omega)
      (by rw [add_assoc,←Nat.cast_add,hxy]; exact one)
      (by rw [add_assoc,←Nat.cast_add,hzy]; exact last)
    change _ ≤ forward A t (b+y) at east
    omega
  · have hxy : x+(y-x)=y := by omega
    have hzy : z+(y-z)=y := by omega
    have west := span_ge (d:=d) (hasArm:=fun u => b+(y:ZMod d)-(u:ZMod d)∈A)
      (u:=y-x) (v:=y-z) (t:=t) (by omega) (by omega) (by omega)
      (by rw [Nat.cast_sub (by omega : x≤y)]; convert one using 1; ring)
      (by rw [Nat.cast_sub (by omega : z≤y)]; convert last using 1; ring)
    change _ ≤ backward A t (b+y) at west
    omega

/-- Insert t vacant sites before the seam and retain the other sites that pass
the two span tests. This works for all lengths at least three. -/
theorem pack {d k t : ℕ} [NeZero d] (hk : 3≤k) (A : Finset (ZMod d))
    (free : CyclicFree k (d-1) d A) (b : ZMod d) :
    ∃C : Finset (ZMod (d+t)), CyclicFree k (d+t-1) (d+t) C ∧ C.card=(keep A t b).card := by
  classical
  have hd := NeZero.pos d
  let _ : NeZero (d+t) := ⟨by omega⟩
  let enc (y : ZMod d) : ZMod (d+t) := (y-b).val
  have decode (y : ZMod d) : (enc y).val=(y-b).val :=
    ZMod.val_natCast_of_lt (by have := ZMod.val_lt (y-b); omega)
  have inv (y : ZMod d) : b+((enc y).val:ZMod d)=y := by
    rw [decode,ZMod.natCast_zmod_val]; abel
  let C := (keep A t b).image enc
  refine ⟨C,?_,card_image_of_injective _ (fun x y he => by rw [←inv x,he,inv])⟩
  intro a h hh sites
  let w (j : ℕ) : ZMod (d+t) := a+((j*h:ℕ):ZMod (d+t))
  let v (j : ℕ) : ZMod d := (w j).val
  have get (j : ℕ) (hj : j<k) : (w j).val<d ∧ b+v j∈keep A t b := by
    obtain ⟨y,hy,he⟩ := mem_image.mp (sites j hj)
    change enc y=w j at he
    change (w j).val<d ∧ b+((w j).val:ZMod d)∈keep A t b
    rw [←he,inv,decode]
    exact ⟨ZMod.val_lt _,hy⟩
  have belong (j : ℕ) (hj : j<k) : b+v j∈A := (mem_filter.mp (get j hj).2).1
  have next (j : ℕ) (hj : j+2<k) : v j+v (j+2)=2*v (j+1) := by
    have eq : (w j).val+(w (j+2)).val=2*(w (j+1)).val :=
      rectify_middle A b (get j (by omega)).1 (get (j+1) (by omega)).1 (get (j+2) hj).1
        (belong j (by omega)) (belong _ hj) (get _ (by omega)).2 (by
          simp only [ZMod.natCast_zmod_val,w]; push_cast; ring)
    simpa [v] using congrArg (fun n : ℕ => (n:ZMod d)) eq
  let s := v 1-v 0
  have steps (j : ℕ) (hj : j+1<k) : v (j+1)=v j+s := by
    induction j with
    | zero => dsimp [s]; abel
    | succ j ih =>
      have e := next j hj
      have vj := ih (by omega)
      change v (j+2)=v (j+1)+s
      linear_combination e + vj
  have prog (j : ℕ) (hj : j<k) : v j=v 0+(j:ZMod d)*s := by
    induction j with
    | zero => simp
    | succ j ih => rw [steps j hj,ih (by omega),Nat.cast_succ]; ring
  have zero := free (b+v 0) s.val (by have := ZMod.val_lt s; omega) (by
    intro j hj
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,add_assoc,←prog j hj]
    exact belong j hj)
  have sz : s=0 := by rw [←ZMod.natCast_zmod_val s,zero,Nat.cast_zero]
  have same := steps 0 (by omega)
  rw [sz,add_zero] at same
  have valEq := congrArg ZMod.val same
  change (((w 1).val:ZMod d)).val=(((w 0).val:ZMod d)).val at valEq
  rw [ZMod.val_natCast_of_lt (get 1 (by omega)).1,ZMod.val_natCast_of_lt (get 0 (by omega)).1] at valEq
  have eq : w 1=w 0 := ZMod.val_injective _ valEq
  have hz : (h:ZMod (d+t))=0 := by simpa [w] using eq
  have hval := congrArg ZMod.val hz
  simpa [ZMod.val_natCast_of_lt (show h<d+t by omega)] using hval

/-- The forward and backward obstruction arcs each occupy at most a half circle. -/
theorem span_le (d t : ℕ) (hasArm : ℕ → Prop) : span d t hasArm≤(d-t)/2 := by
  classical
  unfold span
  apply Finset.sup_le
  intro u hu
  obtain ⟨bound, hv, _⟩ := mem_filter.mp hu
  have := mem_range.mp bound
  omega

set_option maxHeartbeats 800000 in
/-- Count exactly the seam choices that allow one particular middle to remain. -/
theorem count_seams {d : ℕ} [NeZero d] (A : Finset (ZMod d)) (t : ℕ)
    (y : ZMod d) (hy : y∈A) :
    (univ.filter (fun b : ZMod d => y∈keep A t b)).card =
      d-forward A t y-backward A t y := by
  classical
  let f := forward A t y
  let g := backward A t y
  have fg : f+g≤d := by
    have hf := span_le d t (fun u => y+(u:ZMod d)∈A)
    have hg := span_le d t (fun u => y-(u:ZMod d)∈A)
    change f≤_ at hf
    change g≤_ at hg
    omega
  have pass (b : ZMod d) : y∈keep A t b ↔ (y-b).val∈Ico f (d-g) := by
    have := ZMod.val_lt (y-b)
    simp only [keep,mem_filter,hy,true_and,mem_Ico]
    change (f≤_ ∧ g≤_) ↔ (f≤_ ∧ _)
    omega
  have counts : (univ.filter (fun b : ZMod d => y∈keep A t b)).card=(Ico f (d-g)).card := by
    apply card_bij' (fun b _ => (y-b).val) (fun n _ => y-(n:ZMod d))
    · intro b hb
      exact (pass b).mp (mem_filter.mp hb).2
    · intro n hn
      have small : n<d := by have := (mem_Ico.mp hn).2; omega
      apply mem_filter.mpr
      refine ⟨mem_univ _,(pass _).mpr ?_⟩
      rwa [sub_sub_cancel,ZMod.val_natCast_of_lt small]
    · intro b hb
      rw [ZMod.natCast_zmod_val,sub_sub_cancel]
    · intro n hn
      have small : n<d := by have := (mem_Ico.mp hn).2; omega
      change (y-(y-(n:ZMod d))).val=n
      rw [sub_sub_cancel,ZMod.val_natCast_of_lt small]
  rw [counts,Nat.card_Ico]
  change d-g-f=d-f-g
  omega

/-- Average the exact two-arc loss across seams and keep a best seam. -/
theorem transfer {k d t : ℕ} [NeZero d] (hk : 3≤k) (A : Finset (ZMod d))
    (free : CyclicFree k (d-1) d A) :
    ∃C : Finset (ZMod (d+t)), CyclicFree k (d+t-1) (d+t) C ∧
      d*A.card ≤ d*C.card+∑y∈A, (forward A t y+backward A t y) := by
  classical
  have total : (∑ b : ZMod d, (keep A t b).card)=∑y∈A,(d-forward A t y-backward A t y) := by
    calc
      _ = ∑b : ZMod d, ∑y∈A, if y∈keep A t b then 1 else (0:ℕ) := by
        apply sum_congr rfl
        intro b _
        have he : A.filter (fun y => y∈keep A t b)=keep A t b := by
          ext y
          rw [mem_filter]
          exact and_iff_right_of_imp (fun hy => (mem_filter.mp hy).1)
        rw [sum_boole,he]; rfl
      _ = ∑y∈A,(univ.filter (fun b : ZMod d => y∈keep A t b)).card := by rw [sum_comm]; simp
      _ = _ := sum_congr rfl (fun y hy => count_seams A t y hy)
  obtain ⟨b,_,maximal⟩ := univ.exists_max_image (fun b : ZMod d => (keep A t b).card) univ_nonempty
  obtain ⟨C,safe,card⟩ := pack hk A free b
  refine ⟨C,safe,?_⟩
  have bound : (∑y∈A,(d-forward A t y-backward A t y))≤d*C.card := by
    rw [←total,card]
    have h := sum_le_sum (s:=univ) maximal
    simpa [ZMod.card] using h
  calc
    d*A.card = ∑_∈A,d := by simp [mul_comm]
    _ = ∑y∈A, ((d-forward A t y-backward A t y)+(forward A t y+backward A t y)) := by
      apply sum_congr rfl
      intro y _
      have hf := span_le d t (fun u => y+(u:ZMod d)∈A)
      have hg := span_le d t (fun u => y-(u:ZMod d)∈A)
      change forward A t y≤_ at hf
      change backward A t y≤_ at hg
      omega
    _ ≤ _ := by rw [sum_add_distrib]; omega

/-- Forward and backward seam lengths when the source repeats across the new strip. -/
noncomputable def plus {d : ℕ} (A : Finset (ZMod d)) (P : ℕ) (y : ZMod d) :=
  span P 0 (fun u => y+(u:ZMod d)∈A)

noncomputable def minus {d : ℕ} (A : Finset (ZMod d)) (P : ℕ) (y : ZMod d) :=
  span P 0 (fun u => y-(u:ZMod d)∈A)

/-- The included phases of a source site after pruning the two obstruction arcs. -/
def phases {d : ℕ} (A : Finset (ZMod d)) (P : ℕ) (y : ZMod d) (r : ℕ) : Prop :=
  plus A P y≤r ∧ r<P-minus A P y

/-- The target contains all source copies at the allowed phases of the seam. -/
noncomputable def word {d : ℕ} (A : Finset (ZMod d)) (P : ℕ) [NeZero P] (b : ZMod d) : Finset (ZMod P) := by
  classical
  exact univ.filter fun x : ZMod P => b+(x.val:ZMod d)∈A ∧ phases A P (b+(x.val:ZMod d)) x.val

private theorem straight {d P x y z : ℕ} (A : Finset (ZMod d)) (b : ZMod d)
    (hx : x<P) (hy : y<P) (hz : z<P) (one : b+x∈A) (last : b+z∈A)
    (guard : phases A P (b+y) y) (eq : (x:ZMod P)+(z:ZMod P)=2*(y:ZMod P)) :
    x+z=2*y := by
  unfold phases at guard
  rcases raw (by omega) hx hy hz eq with h|h|h
  · exact h
  · have hxy : y+(x-y)=x := by omega
    have hzy : y+(z-y)=z := by omega
    have east := span_ge (d:=P) (hasArm:=fun u => b+(y:ZMod d)+(u:ZMod d)∈A)
      (u:=x-y) (v:=z-y) (t:=0) (by omega) (by omega) (by omega)
      (by rw [add_assoc,←Nat.cast_add,hxy]; exact one)
      (by rw [add_assoc,←Nat.cast_add,hzy]; exact last)
    change _ ≤ plus A P (b+y) at east
    omega
  · have west := span_ge (d:=P) (hasArm:=fun u => b+(y:ZMod d)-(u:ZMod d)∈A)
      (u:=y-x) (v:=y-z) (t:=0) (by omega) (by omega) (by omega)
      (by rw [Nat.cast_sub (by omega : x≤y)]; convert one using 1; ring)
      (by rw [Nat.cast_sub (by omega : z≤y)]; convert last using 1; ring)
    change _ ≤ minus A P (b+y) at west
    omega

/-- Every rotation of the repeated-source word, with its two arcs pruned, is a full cap. -/
theorem word_free {d k P : ℕ} [NeZero d] [NeZero P] (hk : 3≤k)
    (width : P≤2*d) (A : Finset (ZMod d)) (free : CyclicFree k (d-1) d A) (b : ZMod d) :
    CyclicFree k (P-1) P (word A P b) := by
  classical
  intro a h hh sites
  let w (j : ℕ) : ZMod P := a+((j*h:ℕ):ZMod P)
  let u (j : ℕ) : ℤ := (w j).val
  let step := u 1-u 0
  have bound (j : ℕ) : (w j).val<P := ZMod.val_lt _
  have get (j : ℕ) (hj : j<k) : b+((w j).val:ZMod d)∈A ∧ phases A P (b+((w j).val:ZMod d)) (w j).val :=
    (mem_filter.mp (sites j hj)).2
  have recur (j : ℕ) (hj : j+2<k) : u j+u (j+2)=2*u (j+1) := by
    have e := straight A b (bound j) (bound (j+1)) (bound (j+2)) (get j (by omega)).1
      (get (j+2) hj).1 (get (j+1) (by omega)).2 (by simp only [ZMod.natCast_zmod_val,w]; push_cast; ring)
    dsimp [u]
    exact_mod_cast e
  have inc (j : ℕ) (hj : j+1<k) : u (j+1)=u j+step := by
    induction j with
    | zero => dsimp [step]; omega
    | succ j ih =>
      change u (j+2)=u (j+1)+step
      linear_combination recur j hj + ih (by omega)
  have line (j : ℕ) (hj : j<k) : u j=u 0+(j:ℤ)*step := by
    induction j with
    | zero => simp
    | succ j ih => rw [inc j hj,ih (by omega),Nat.cast_succ]; ring
  let s : ZMod d := (step:ZMod d)
  have zero := free (b+((u 0:ℤ):ZMod d)) s.val (by have := ZMod.val_lt s; omega) (by
    intro j hj
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,add_assoc]
    have e := congrArg (fun v : ℤ => (v:ZMod d)) (line j hj)
    push_cast at e
    change b+(((u 0:ℤ):ZMod d)+(j:ZMod d)*(step:ZMod d))∈A
    rw [←e]
    simpa [u] using (get j hj).1)
  have sz : (step:ZMod d)=0 := by change s=0; rw [←ZMod.natCast_zmod_val s,zero,Nat.cast_zero]
  have divides := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp sz
  have e2 : ((w 2).val:ℤ)=((w 0).val:ℤ)+2*step := line 2 (by omega)
  have f0 := bound 0
  have f2 := bound 2
  have small : |step|<(d:ℤ) := by
    rw [abs_lt]
    omega
  have zs := Int.eq_zero_of_abs_lt_dvd divides small
  have same := inc 0 (by omega)
  rw [zs,add_zero] at same
  have eq : w 1=w 0 := ZMod.val_injective _ (by exact_mod_cast (show ((w 1).val:ℤ)=(w 0).val from same))
  have hz : (h:ZMod P)=0 := by simpa [w] using eq
  have hp := NeZero.pos P
  simpa [ZMod.val_natCast_of_lt (show h<P by omega)] using congrArg ZMod.val hz

private theorem allowable {d P : ℕ} [NeZero P] (A : Finset (ZMod d)) (y : ZMod d) :
    (∑ x : ZMod P, if phases A P y x.val then (1:ℕ) else 0) =
      P-minus A P y-plus A P y := by
  classical
  rw [sum_boole]
  change (univ.filter (fun x : ZMod P => phases A P y x.val)).card=_
  rw [←Nat.card_Ico (a:=plus A P y) (b:=P-minus A P y)]
  apply card_bij' (s:=univ.filter (fun x : ZMod P => phases A P y x.val)) (t:=Ico (plus A P y) (P-minus A P y)) (fun x _ => x.val) (fun n _ => (n:ZMod P))
  · intro x hx
    exact mem_Ico.mpr (mem_filter.mp hx).2
  · intro n hn
    have h := mem_Ico.mp hn
    have small : n<P := by omega
    exact mem_filter.mpr ⟨mem_univ _,by rw [ZMod.val_natCast_of_lt small]; exact h⟩
  · intro x _
    exact ZMod.natCast_zmod_val _
  · intro n hn
    have := (mem_Ico.mp hn).2
    exact ZMod.val_natCast_of_lt (by omega)

/-- Repeating the source across the extra strip retains its original density
before pruning. The only term on the right besides the final cap size is the
sum of the two maximal seam lengths at each source site. -/
theorem overlap_transfer {d P k : ℕ} [NeZero d] [NeZero P]
    (hk : 3≤k) (width : P≤2*d) (A : Finset (ZMod d)) (free : CyclicFree k (d-1) d A) :
    ∃C : Finset (ZMod P), CyclicFree k (P-1) P C ∧
      P*A.card ≤ d*C.card+∑y∈A, (plus A P y + minus A P y) := by
  classical
  have col (x : ZMod P) :
      (∑ b : ZMod d, if b+(x.val:ZMod d)∈A ∧ phases A P (b+(x.val:ZMod d)) x.val then (1:ℕ) else 0)
      = ∑ y∈A, if phases A P y x.val then (1:ℕ) else 0 := by
    have e := Equiv.sum_comp (Equiv.addRight (x.val:ZMod d))
      (fun y => if y∈A ∧ phases A P y x.val then (1:ℕ) else 0)
    change (∑ b : ZMod d, if b+(x.val:ZMod d)∈A ∧ phases A P (b+(x.val:ZMod d)) x.val then 1 else 0)
      = ∑ y : ZMod d, if y∈A ∧ phases A P y x.val then 1 else 0 at e
    rw [e]
    simp [ite_and]
  have total : (∑ b : ZMod d, (word A P b).card) = ∑y∈A,(P-minus A P y-plus A P y) := by
    calc
      _ = ∑ b : ZMod d, ∑ x : ZMod P,
        if b+(x.val:ZMod d)∈A ∧ phases A P (b+(x.val:ZMod d)) x.val then 1 else 0 := by
          simp [word,sum_boole]
      _ = ∑ x : ZMod P, ∑ y∈A, if phases A P y x.val then 1 else 0 := by
        rw [sum_comm]; exact sum_congr rfl (fun x _ => col x)
      _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun y _ => allowable A y)
  obtain ⟨b,_,maximal⟩ := univ.exists_max_image (fun b : ZMod d => (word A P b).card) univ_nonempty
  refine ⟨word A P b,word_free hk width A free b,?_⟩
  have bound : (∑y∈A,(P-minus A P y-plus A P y))≤d*(word A P b).card := by
    rw [←total]
    have h := sum_le_sum (s:=univ) maximal
    simpa [ZMod.card] using h
  calc
    P*A.card = ∑_∈A,P := by simp [mul_comm]
    _ = ∑y∈A, ((P-minus A P y-plus A P y)+(plus A P y+minus A P y)) := by
      apply sum_congr rfl
      intro y _
      have hf := span_le P 0 (fun u => y+(u:ZMod d)∈A)
      have hg := span_le P 0 (fun u => y-(u:ZMod d)∈A)
      change plus A P y≤_ at hf
      change minus A P y≤_ at hg
      omega
    _ ≤ _ := by rw [sum_add_distrib]; omega

private theorem plus_hit {d P : ℕ} (A : Finset (ZMod d)) (y : ZMod d) (h : 0<plus A P y) :
    y+y+(P:ZMod d)∈A+A := by
  obtain ⟨u,v,uv,one,two,_,_⟩ := (span_gt_iff (fun u => y+(u:ZMod d)∈A)).mp h
  rw [add_zero] at uv
  exact mem_add.mpr ⟨_,one,_,two,by rw [←uv,Nat.cast_add]; abel⟩

private theorem minus_hit {d P : ℕ} (A : Finset (ZMod d)) (y : ZMod d) (h : 0<minus A P y) :
    y+y-(P:ZMod d)∈A+A := by
  obtain ⟨u,v,uv,one,two,_,_⟩ := (span_gt_iff (fun u => y-(u:ZMod d)∈A)).mp h
  rw [add_zero] at uv
  exact mem_add.mpr ⟨_,one,_,two,by rw [←uv,Nat.cast_add]; abel⟩

private def hits {d : ℕ} (A : Finset (ZMod d)) (P : ℕ) (y : ZMod d) : ℕ :=
  (if y+y+(P:ZMod d)∈A+A then 1 else 0)+(if y+y-(P:ZMod d)∈A+A then 1 else 0)

private theorem span_hits {d : ℕ} (A : Finset (ZMod d)) (P : ℕ) (y : ZMod d) :
    2*(plus A P y+minus A P y) ≤ P*hits A P y := by
  have hf := span_le P 0 (fun u => y+(u:ZMod d)∈A)
  have hg := span_le P 0 (fun u => y-(u:ZMod d)∈A)
  change plus A P y≤_ at hf
  change minus A P y≤_ at hg
  have f := plus_hit (P:=P) A y
  have g := minus_hit (P:=P) A y
  unfold hits
  split_ifs <;> simp_all <;> omega

private theorem sum_hits {d : ℕ} (A : Finset (ZMod d)) (I : Finset ℕ)
    (unique : Set.InjOn (fun P : ℕ => (P:ZMod d)) (I:Set ℕ)) (y : ZMod d) :
    (∑P∈I,hits A P y) ≤ 2*(A+A).card := by
  classical
  have count (f : ℕ → ZMod d) (inj : Set.InjOn f (I:Set ℕ)) :
      (∑n∈I, if f n∈A+A then 1 else (0:ℕ))≤(A+A).card := by
    rw [sum_boole]
    let K := I.filter (fun n => f n∈A+A)
    change K.card≤_
    have e := card_image_of_injOn (s:=K) (f:=f) (fun x hx z hz => inj (mem_filter.mp hx).1 (mem_filter.mp hz).1)
    rw [←e]
    exact card_le_card (fun _ hu => by obtain ⟨n,hn,rfl⟩ := mem_image.mp hu; exact (mem_filter.mp hn).2)
  have plus := count (fun n => y+y+(n:ZMod d)) (fun x hx z hz he => unique hx hz (add_left_cancel he))
  have minus := count (fun n => y+y-(n:ZMod d)) (fun x hx z hz he => unique hx hz (sub_right_inj.mp he))
  simp only [hits,sum_add_distrib]
  omega

/-- Among any target periods ≤ 2d with distinct residues modulo d, one has
cap density at least the source density times (1−|A+A|/|I|).
A consecutive list of up to d target periods has distinct residues. -/
theorem sumset_transfer {d k : ℕ} [NeZero d] (hk : 3≤k) (A : Finset (ZMod d))
    (free : CyclicFree k (d-1) d A) (I : Finset ℕ) (nonempty : I.Nonempty)
    (range : ∀P∈I, 0<P ∧ P≤2*d)
    (unique : Set.InjOn (fun P : ℕ => (P:ZMod d)) (I:Set ℕ)) :
    ∃P∈I, ∃C : Finset (ZMod P), CyclicFree k (P-1) P C ∧
      I.card*P*A.card ≤ d*I.card*C.card+P*A.card*(A+A).card := by
  classical
  let count (P : ℕ) := ∑y∈A,hits A P y
  have total : (∑P∈I,count P) ≤ 2*A.card*(A+A).card := by
    unfold count
    rw [sum_comm]
    calc
      _ ≤ ∑_∈A, 2*(A+A).card := sum_le_sum (fun y _ => sum_hits A I unique y)
      _ = _ := by simp; ring
  obtain ⟨P,hP,least⟩ := I.exists_min_image count nonempty
  have hi : I.card*count P≤2*A.card*(A+A).card := by
    have e := (sum_le_sum (s:=I) least).trans total
    simpa using e
  let _ : NeZero P := ⟨(range P hP).1.ne'⟩
  obtain ⟨C,freeC,hc⟩ := overlap_transfer hk (range P hP).2 A free
  refine ⟨P,hP,C,freeC,?_⟩
  have low : 2*(∑y∈A,(plus A P y+minus A P y))≤P*count P := by
    simp only [count,mul_sum]
    exact sum_le_sum (fun y _ => span_hits A P y)
  have q₁ := Nat.mul_le_mul_left (2*I.card) hc
  have q₂ := Nat.mul_le_mul_left I.card low
  have q₃ := Nat.mul_le_mul_left P hi
  nlinarith only [q₁,q₂,q₃]

end Erdos142CircularSeams
