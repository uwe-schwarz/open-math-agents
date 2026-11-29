import Erdos142MechanicalRotation

/-! # Cyclic thickening from three-term to five-term progressions

When adjacent integer increments have two consecutive values, a five-site
walk has either two equal successive increments or equal two-step increments
at positions zero, two and four. A cyclic three-term cap therefore excludes
all such walks after removing pairs of difference ±1 or twice difference ±1.
-/

namespace Erdos142FiveThickening
open Finset Erdos142General.Periodic Erdos142MechanicalRotation

/-- Relative residues that can mask a rounded three-point subprogression. -/
def Forbidden {d : ℕ} (e : ZMod d) : Prop := e=1 ∨ e= -1 ∨ 2*e=1 ∨ 2*e= -1

private theorem add_step {v : ℕ} (hv : 0<v) (r t j : ℕ) :
    offset v r t (j+1)=offset v r t j+t/v ∨
    offset v r t (j+1)=offset v r t j+(t/v+1) := by
  have eq : r+(j+1)*t=((r+j*t)%v+t%v)+v*((r+j*t)/v+t/v) := by
    have held := Nat.div_add_mod (r+j*t) v
    have next := Nat.div_add_mod t v
    calc
      _ = (r+j*t)+t := by ring
      _ = _ := (congrArg₂ (·+·) held.symm next.symm).trans (by ring)
  have tiny := (Nat.div_lt_iff_lt_mul hv).mpr (show (r+j*t)%v+t%v<2*v by
    have := Nat.mod_lt (r+j*t) hv
    have := Nat.mod_lt t hv
    omega)
  have val : ((r+j*t)%v+t%v)/v=0 ∨ ((r+j*t)%v+t%v)/v=1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ tiny)
  rcases val with h|h <;> simp only [offset,eq,Nat.add_mul_div_left _ _ hv,h] <;> omega

private theorem three {d : ℕ} [NeZero d] {A : Finset (ZMod d)} (free : CyclicFree 3 (d-1) d A)
    {x c : ZMod d} (one : x∈A) (two : x+c∈A) (last : x+c+c∈A) : c=0 := by
  have cv := free x c.val (by have := ZMod.val_lt c; omega) (by
    intro j hj
    interval_cases j <;> simp [two,one,two_mul,←add_assoc,last])
  calc c = (c.val:ZMod d) := (ZMod.natCast_zmod_val c).symm
       _ = 0 := by rw [cv,Nat.cast_zero]

private theorem straight {k d v : ℕ} [NeZero d] (hk : 5≤k) (hv : 0<v) {r t : ℕ} (small : r<v)
    {A : Finset (ZMod d)} (free : CyclicFree 3 (d-1) d A)
    (avoid : ∀x∈A, ∀ e : ZMod d, Forbidden e → x+e∉A) (a : ZMod d)
    (sites : ∀j<k, a+(offset v r t j:ZMod d)∈A) : ¬Bent k v r t := by
  let c := t/v
  let w (j : ℕ) := a+(offset v r t j:ZMod d)
  let e (j : ℕ) := offset v r t (j+1)-offset v r t j
  have steps (j : ℕ) : e j=c ∨ e j=c+1 := by
    rcases add_step hv r t j with h|h <;> simp [e,c,h]
  have next (j : ℕ) : offset v r t (j+1)=offset v r t j+e j := by
    rcases add_step hv r t j with h|h <;> simp [e,h]
  have walk (j : ℕ) : w (j+1)=w j+(e j:ZMod d) := by simp only [w,next j,Nat.cast_add,add_assoc]
  have misses {j : ℕ} (hj : j+1<k) {z : ZMod d} (eq : (e j:ZMod d)=z) (bad : Forbidden z) : False := by
    apply avoid (w j) (sites j (by omega)) z bad
    rw [←eq,←walk]
    exact sites _ hj
  have linear (b : ℕ) (all : ∀j,j+1<k → e j=b) : ¬Bent k v r t := by
    have form (j : ℕ) (hj : j<k) : offset v r t j=j*b := by
      induction j with
      | zero => simp [offset,Nat.div_eq_of_lt small]
      | succ j ih => rw [next j,all j hj,ih (by omega),Nat.succ_mul]
    have unit : offset v r t 1=b := by simpa using form 1 (by omega)
    exact fun bent => bent (fun j hj => by rw [unit,form j hj])
  by_cases c0 : (c:ZMod d)=0
  · apply linear c
    intro j hj
    rcases steps j with eq|eq
    · exact eq
    · exact (misses hj (by simp [eq,c0] : (e j:ZMod d)=1) (Or.inl rfl)).elim
  by_cases c1 : (c:ZMod d)+1=0
  · apply linear (c+1)
    intro j hj
    rcases steps j with eq|eq
    · exact (misses hj (by rw [eq]; linear_combination c1 : (e j:ZMod d)= -1) (Or.inr (Or.inl rfl))).elim
    · exact eq
  have no_repeat (j : ℕ) (hj : j+2<k) (eq : e j=e (j+1)) : False := by
    have kill := three free (sites j (by omega)) (by rw [←walk j]; exact sites _ (by omega))
      (by rw [←walk j,eq,←walk (j+1)]; exact sites _ hj)
    rcases steps j with h|h
    · exact c0 (h ▸ kill)
    · exact c1 (by simpa [h] using kill)
  have pair (j : ℕ) (hj : j+2<k) : e j+e (j+1)=2*c+1 := by
    rcases steps j with h|h <;> rcases steps (j+1) with h'|h'
    all_goals first | exact (no_repeat j hj (h.trans h'.symm)).elim | omega
  have twice (j : ℕ) (hj : j+2<k) : w (j+2)=w j+((2*c+1:ℕ):ZMod d) := by
    rw [walk (j+1),walk j,add_assoc,←Nat.cast_add,pair j hj]
  have kill := three free (sites 0 (by omega)) (by rw [←twice 0 (by omega)]; exact sites 2 (by omega))
    (by rw [←twice 0 (by omega),←twice 2 (by omega)]; exact sites 4 (by omega))
  push_cast at kill
  rcases steps 0 with h|h
  · apply (misses (j:=0) (by omega) rfl (Or.inr (Or.inr (Or.inr ?_)))).elim
    rw [h]
    linear_combination kill
  · apply (misses (j:=0) (by omega) rfl (Or.inr (Or.inr (Or.inl ?_)))).elim
    rw [h,Nat.cast_add,Nat.cast_one]
    linear_combination kill

/-- A guarded cyclic three-term cap thickens by a factor of exactly `k−1`.
The new cap excludes every nonzero cyclic step, including at composite moduli. -/
theorem pack {d k : ℕ} [NeZero d] (hk : 5≤k) (A : Finset (ZMod d))
    (free : CyclicFree 3 (d-1) d A)
    (avoid : ∀x∈A, ∀ e : ZMod d, Forbidden e → x+e∉A) :
    ∃C : Finset (ZMod (d*(k-1))), CyclicFree k (d*(k-1)-1) (d*(k-1)) C ∧ (k-1)*A.card≤C.card := by
  let v := k-1
  have hv : 0<v := by dsimp [v]; omega
  have hd := NeZero.pos d
  have full : CyclicFree k (d-1) d A := fun a h hh sites => free a h hh (fun j hj => sites j (by omega))
  have hi : (k-1)*(1*(d*v-1))+v≤(k-1)*d*v := by
    rw [one_mul,show k-1=v from rfl]
    have eq : d*v-1+1=d*v := by have := Nat.mul_pos hd hv; omega
    calc
      _ = v*(d*v-1+1) := by ring
      _ ≤ v*d*v := by rw [eq,mul_assoc]
  obtain ⟨C,safe,count⟩ := Erdos142MechanicalRotation.pack (k:=k) (d:=d) (v:=v) (u:=1)
    (by omega) hd hv (by simp [v]) hi A full (fun _ => range v) (fun _ _ => subset_rfl) (by
      intro a ha r hr h hh hD bent
      by_contra! sites
      exact straight hk hv (mem_range.mp hr) free avoid a sites bent)
  exact ⟨C,safe,by simpa [v,mul_comm] using count⟩

private noncomputable def badUnits {d : ℕ} [NeZero d] (x : ZMod d) :
    Finset (ZMod d)ˣ := by
  classical
  exact univ.filter (fun u : (ZMod d)ˣ => Forbidden ((u:ZMod d)*x))

private theorem bad_count {d : ℕ} [NeZero d] (x : ZMod d) : (badUnits x).card≤4 := by
  classical
  let invs (z : ZMod d) := univ.filter (fun u : (ZMod d)ˣ => (u:ZMod d)*z=1)
  have atMost (z : ZMod d) : (invs z).card≤1 := by
    apply card_le_one_iff.mpr
    intro u v hu hv
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    apply Units.ext
    calc (u:ZMod d) = (u:ZMod d)*((v:ZMod d)*z) := by rw [hv',mul_one]
         _ = (v:ZMod d)*((u:ZMod d)*z) := by ring
         _ = _ := by rw [hu',mul_one]
  let options : Finset (ZMod d) := {x,-x,2*x,-(2*x)}
  have op : options.card≤4 := by
    calc
      _ ≤ ({-x,2*x,-(2*x)} : Finset (ZMod d)).card+1 := card_insert_le _ _
      _ ≤ (({2*x,-(2*x)} : Finset (ZMod d)).card+1)+1 := by gcongr; exact card_insert_le _ _
      _ ≤ 4 := by have := card_insert_le (2*x) ({-(2*x)} : Finset (ZMod d)); simp at this; omega
  have sub : badUnits x⊆options.biUnion invs := by
    intro u hu
    have h : Forbidden ((u:ZMod d)*x) := (mem_filter.mp hu).2
    rcases h with h|h|h|h
    · exact mem_biUnion.mpr ⟨x,by simp [options],mem_filter.mpr ⟨mem_univ _,h⟩⟩
    · exact mem_biUnion.mpr ⟨-x,by simp [options],mem_filter.mpr ⟨mem_univ _,by rw [mul_neg,h,neg_neg]⟩⟩
    · exact mem_biUnion.mpr ⟨2*x,by simp [options],mem_filter.mpr ⟨mem_univ _,by linear_combination h⟩⟩
    · exact mem_biUnion.mpr ⟨-(2*x),by simp [options],mem_filter.mpr ⟨mem_univ _,by linear_combination -h⟩⟩
  calc
    _ ≤ _ := (card_le_card sub).trans (card_biUnion_le (s:=options) (t:=invs))
    _ ≤ ∑_∈options,1 := sum_le_sum (fun z _ => atMost z)
    _ ≤ _ := by simpa using op

/-- A single multiplicative reorientation and deletion supplies the four
guard inequalities. The cardinality loss is at most `4*|A|²/φ(d)`. -/
theorem reorient {d : ℕ} [NeZero d] (A : Finset (ZMod d)) (free : CyclicFree 3 (d-1) d A) :
    ∃ B : Finset (ZMod d), CyclicFree 3 (d-1) d B ∧
      (∀x∈B, ∀e : ZMod d, Forbidden e → x+e∉B) ∧
      Fintype.card (ZMod d)ˣ*A.card≤Fintype.card (ZMod d)ˣ*B.card+4*A.card^2 := by
  classical
  let forbidden (x : ZMod d) := A.biUnion (fun y => badUnits (y-x))
  let lost (u : (ZMod d)ˣ) := A.filter (fun x => u∈forbidden x)
  have bound (x : ZMod d) : (forbidden x).card≤4*A.card := calc
    _ ≤ ∑ y∈A,(badUnits (y-x)).card := card_biUnion_le
    _ ≤ ∑ _∈A,4 := sum_le_sum (fun y _ => bad_count _)
    _ = _ := by simp [mul_comm]
  have total : (∑u,(lost u).card)≤4*A.card^2 := calc
    _ = ∑u: (ZMod d)ˣ, ∑x∈A, if u∈forbidden x then 1 else (0:ℕ) := by simp [lost]
    _ = ∑x∈A,(forbidden x).card := by rw [sum_comm]; simp
    _ ≤ ∑_∈A,4*A.card := sum_le_sum (fun x _ => bound x)
    _ = _ := by simp; ring
  obtain ⟨u,_,least⟩ := univ.exists_min_image (fun v : (ZMod d)ˣ => (lost v).card) univ_nonempty
  have small : Fintype.card (ZMod d)ˣ*(lost u).card≤4*A.card^2 := by
    have h := (sum_le_sum (s:=univ) least).trans total
    simpa using h
  let G := A\lost u
  let B := G.image (fun x => (u:ZMod d)*x)
  have size : B.card=G.card := card_image_of_injective _ (fun _ _ eq => u.isUnit.mul_right_inj.mp eq)
  have unmap {x : ZMod d} (mem : x∈B) : (↑(u⁻¹):ZMod d)*x∈A := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
    simpa [←mul_assoc] using (mem_sdiff.mp hx).1
  refine ⟨B,?_,?_,?_⟩
  · intro x h hh sites
    have h0 := unmap (sites 0 (by decide))
    have h1 := unmap (sites 1 (by decide))
    have h2 := unmap (sites 2 (by decide))
    simp only [zero_mul,Nat.cast_zero,add_zero] at h0
    simp only [one_mul,mul_add] at h1
    have h2' : (↑(u⁻¹):ZMod d)*x+(↑(u⁻¹):ZMod d)*(h:ZMod d)+(↑(u⁻¹):ZMod d)*(h:ZMod d)∈A := by
      convert h2 using 1; push_cast; ring
    have hz := three free h0 h1 h2'
    have hmod : (h:ZMod d)=0 := u⁻¹.isUnit.mul_right_inj.mp (by simpa using hz)
    have hd := NeZero.pos d
    simpa only [ZMod.val_natCast_of_lt (by omega : h<d),ZMod.val_zero] using congrArg ZMod.val hmod
  · intro x hx e he hxe
    obtain ⟨y,hy,hxy⟩ := mem_image.mp hx
    obtain ⟨z,hz,hxz⟩ := mem_image.mp hxe
    have eq : (u:ZMod d)*(z-y)=e := by rw [mul_sub,hxy,hxz]; abel
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,mem_biUnion.mpr
      ⟨z,(mem_sdiff.mp hz).1,mem_filter.mpr ⟨mem_univ _,eq ▸ he⟩⟩⟩)
  · have hc := card_sdiff_add_card_eq_card (filter_subset (fun x => u∈forbidden x) A)
    change G.card+(lost u).card=A.card at hc
    have ident := congrArg (fun n => Fintype.card (ZMod d)ˣ*n) hc
    simp only [mul_add] at ident
    rw [size]
    omega

/-- A cyclic three-term cap transfers to a full cyclic `k`-term cap for every
`k≥5`. The multiplicative cardinality error is uniform in the input modulus. -/
theorem from_three {d k : ℕ} [NeZero d] (hk : 5≤k) (A : Finset (ZMod d))
    (free : CyclicFree 3 (d-1) d A) :
    ∃C : Finset (ZMod (d*(k-1))), CyclicFree k (d*(k-1)-1) (d*(k-1)) C ∧
      (k-1)*Fintype.card (ZMod d)ˣ*A.card≤Fintype.card (ZMod d)ˣ*C.card+(k-1)*(4*A.card^2) := by
  obtain ⟨B,bfree,avoid,close⟩ := reorient A free
  obtain ⟨C,cfree,csize⟩ := pack hk B bfree avoid
  refine ⟨C,cfree,?_⟩
  calc
    _ = (k-1)*(Fintype.card (ZMod d)ˣ*A.card) := by ring
    _ ≤ (k-1)*(Fintype.card (ZMod d)ˣ*B.card+4*A.card^2) := Nat.mul_le_mul_left _ close
    _ = Fintype.card (ZMod d)ˣ*((k-1)*B.card)+(k-1)*(4*A.card^2) := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ csize) _

end Erdos142FiveThickening
