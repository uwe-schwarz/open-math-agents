import Erdos142PeriodicDensity

/-! # Bounds for the unrestricted maximum from rewarded periodic windows -/

namespace Erdos142WindowPressure

open Finset Erdos142General Erdos142General.Periodic

/-- The occupied offsets in a window of length n starting at x. -/
def window {p : ℕ} (W : Finset (ZMod p)) (n : ℕ) (x : ZMod p) : Finset ℕ :=
  (range n).filter fun i => x+(i:ZMod p) ∈ W

/-- Window starts with at least t occupied offsets. -/
def marked {p : ℕ} [NeZero p] (W : Finset (ZMod p)) (n t : ℕ) : Finset (ZMod p) :=
  univ.filter fun x => t≤(window W n x).card

/-- An upper certificate for the maximum periodic occupied density plus beta times
the frequency of windows meeting the specified threshold. -/
def Upper (k D n t : ℕ) (β u : ℝ) : Prop :=
  ∀ (p : ℕ) [NeZero p] (W : Finset (ZMod p)), CyclicFree k D p W →
    (W.card:ℝ)+β*(marked W n t).card≤(p:ℝ)*u

/-- Length of the interval lost from the padded block by moving the window j sites. -/
def missing (n D j : ℕ) : ℕ := min n j-(j-D)

theorem missing_eq {n D j : ℕ} (hj : j≤n+D) :
    missing n D j=min j (min (n+D-j) (min D n)) := by unfold missing; omega

/-- A shifted window of the padded interval loses an interval of the indicated
length. Each individual window count inherits the unrestricted cap bound there. -/
theorem profile {k D n j : ℕ} (hj : j<n+D) (A : Finset ℕ)
    (fit : A ⊆ range n) (free : APFree k A) :
    let W := A.image fun x : ℕ => (x:ZMod (n+D))
    A.card≤(window W n (j:ZMod (n+D))).card+r k (missing n D j) := by
  let p := n+D
  let _ : NeZero p := ⟨by dsimp [p]; omega⟩
  let W := A.image fun x : ℕ => (x:ZMod p)
  let u := j-D
  let lost (x : ℕ) := u≤x ∧ x<j
  let E := A.filter lost
  let T := A.filter fun x => ¬lost x
  have eqc : E.card+T.card=A.card := card_filter_add_card_filter_not lost
  let short := (range (missing n D j)).filter fun x => u+x∈A
  have bound : short.card≤r k (missing n D j) := by
    apply le_r (filter_subset _ _)
    intro a d terms
    apply free (u+a) d
    intro i hi
    simpa only [Nat.add_assoc] using (mem_filter.mp (terms i hi)).2
  have e : E.card≤short.card := by
    apply card_le_card_of_injOn (fun x => x-u)
    · intro x hx
      obtain ⟨hA,lo,hi⟩ := mem_filter.mp hx
      have low := mem_range.mp (fit hA)
      apply mem_filter.mpr
      constructor
      · apply mem_range.mpr
        change x-u < min n j-u
        omega
      · change u+(x-u)∈A
        rwa [Nat.add_sub_of_le lo]
    · intro x hx y hy he
      change x-u=y-u at he
      have ix := (mem_filter.mp hx).2.1
      have iy := (mem_filter.mp hy).2.1
      omega
  let offset (x : ℕ) := if j≤x then x-j else x+p-j
  have shift (x : ℕ) : (j:ZMod p)+(offset x:ℕ)=x := by
    by_cases hx : j≤x
    · rw [show offset x=x-j from by simp [offset,hx],←Nat.cast_add,Nat.add_sub_of_le hx]
    · rw [show offset x=x+p-j from by simp [offset,hx],←Nat.cast_add,
          Nat.add_sub_of_le (show j≤x+p by dsimp [p]; omega),Nat.cast_add,ZMod.natCast_self,add_zero]
  have keep : T.card≤(window W n (j:ZMod p)).card := by
    apply card_le_card_of_injOn offset
    · intro x hx
      obtain ⟨hA,hnl⟩ := mem_filter.mp hx
      have low := mem_range.mp (fit hA)
      change ¬(j-D≤x ∧ x<j) at hnl
      apply mem_filter.mpr
      constructor
      · apply mem_range.mpr
        dsimp [offset,p]
        split_ifs <;> omega
      · rw [shift]; exact mem_image.mpr ⟨x,hA,rfl⟩
    · intro x hx y hy he
      have ex : (x:ZMod p)=y := by rw [←shift x,←shift y,he]
      have vx := congrArg ZMod.val ex
      have ix := mem_range.mp (fit (mem_filter.mp hx).1)
      have iy := mem_range.mp (fit (mem_filter.mp hy).1)
      rwa [ZMod.val_natCast_of_lt (show x<p by dsimp [p]; omega),
        ZMod.val_natCast_of_lt (show y<p by dsimp [p]; omega)] at vx
  change A.card≤(window W n (j:ZMod p)).card+_
  omega

/-- Any nondecreasing bonus for window cardinality can be tested against the
entire clipped interval profile from a single extremizer. -/
theorem reward_profile {k D n : ℕ} (hk : 0<k) (hp : 0<n+D)
    (g : ℕ → ℝ) (mono : Monotone g) (u : ℝ)
    (upper : ∀(p : ℕ) [NeZero p] (W : Finset (ZMod p)), CyclicFree k D p W →
      (W.card:ℝ)+(∑j∈range p,g (window W n (j:ZMod p)).card)≤(p:ℝ)*u) :
    (r k n:ℝ)+(∑j∈range (n+D),g (r k n-r k (missing n D j)))≤(n+D:ℕ)*u := by
  obtain ⟨A,fit,free,card⟩ := r_spec hk n
  let _ : NeZero (n+D) := ⟨hp.ne'⟩
  let W := A.image fun x : ℕ => (x:ZMod (n+D))
  have hw : CyclicFree k D (n+D) W ∧ W.card=A.card :=
    repeat_image hp fit (fun a d _ terms => free a d terms)
  calc
    (r k n:ℝ)+(∑j∈range (n+D),g (r k n-r k (missing n D j))) ≤
        (W.card:ℝ)+(∑j∈range (n+D),g (window W n (j:ZMod (n+D))).card) := by
      rw [hw.2,card]
      apply add_le_add_right
      apply sum_le_sum
      intro j hj
      apply mono
      have hi := profile (D:=D) (mem_range.mp hj) A fit free
      change A.card≤(window W n _).card+_ at hi
      omega
    _ ≤ (n+D:ℕ)*u := upper _ _ hw.1

/-- Window starts whose omitted interval has at most h sites. -/
def eligible (n D h : ℕ) : Finset ℕ :=
  (range (n+D)).filter fun j => missing n D j≤h

/-- All eligible starts are marked once the cap exceeds the threshold by r(k,h). -/
theorem marked_profile {k D n h t : ℕ} (hp : 0<n+D) (A : Finset ℕ)
    (fit : A ⊆ range n) (free : APFree k A) (size : t+r k h≤A.card) :
    letI : NeZero (n+D) := ⟨hp.ne'⟩
    (eligible n D h).card≤(marked (A.image fun x : ℕ => (x:ZMod (n+D))) n t).card := by
  let _ : NeZero (n+D) := ⟨hp.ne'⟩
  let W := A.image fun x : ℕ => (x:ZMod (n+D))
  apply card_le_card_of_injOn (fun j : ℕ => (j:ZMod (n+D)))
  · intro j hj
    obtain ⟨ltj,len⟩ := mem_filter.mp hj
    have prof := profile (D:=D) (mem_range.mp ltj) A fit free
    have sm := r_mono k len
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    change A.card ≤ (window W n (j:ZMod (n+D))).card+r k (missing n D j) at prof
    change t≤(window W n (j:ZMod (n+D))).card
    omega
  · intro x hx y hy he
    have vx := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hx).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hy).1)] at vx

/-- Both ends contribute, and all starts qualify once the omitted interval fits. -/
theorem eligible_card {n D h : ℕ} :
    (eligible n D h).card = if min D n≤h then n+D else 2*h+1 := by
  by_cases full : min D n≤h
  · simp only [full, ↓reduceIte]
    have full' : eligible n D h=range (n+D) := by
      ext j
      constructor
      · exact fun hj => (mem_filter.mp hj).1
      · intro hj
        apply mem_filter.mpr ⟨hj,?_⟩
        rw [missing_eq (Nat.le_of_lt (mem_range.mp hj))]
        omega
    rw [full',card_range]
  · simp only [full, ↓reduceIte]
    have shape : eligible n D h=range (h+1) ∪ Ico (n+D-h) (n+D) := by
      ext j
      simp only [eligible,mem_filter,mem_range,mem_union,mem_Ico]
      by_cases hj : j<n+D
      · rw [missing_eq hj.le]; omega
      · omega
    have sep : Disjoint (range (h+1)) (Ico (n+D-h) (n+D)) := by
      apply disjoint_left.mpr
      intro j left right
      have := mem_range.mp left
      have := (mem_Ico.mp right).1
      omega
    rw [shape,card_union_of_disjoint sep,card_range,Nat.card_Ico]
    omega

/-- A certified periodic reward gives a finite dichotomy for unrestricted caps. -/
theorem alternative {k D n h t : ℕ} {β u : ℝ} (hk : 0<k) (hn : h<n)
    (hb : 0≤β) (upper : Upper k D n t β u) :
    r k n<t+r k h ∨ (r k n:ℝ)+β*(eligible n D h).card≤(n+D:ℕ)*u := by
  by_cases sm : r k n<t+r k h
  · exact Or.inl sm
  right
  obtain ⟨A,fit,free,card⟩ := r_spec hk n
  let _ : NeZero (n+D) := ⟨by omega⟩
  let W := A.image fun x : ℕ => (x:ZMod (n+D))
  have hw : CyclicFree k D (n+D) W ∧ W.card=A.card :=
    repeat_image (by omega) fit (fun a d _ pros => free a d pros)
  have hm : (eligible n D h).card≤(marked W n t).card :=
    marked_profile (by omega) A fit free (by omega)
  calc
    (r k n:ℝ)+β*(eligible n D h).card ≤ (W.card:ℝ)+β*(marked W n t).card := by
      rw [hw.2,card]; gcongr
    _ ≤ (n+D:ℕ)*u := upper _ _ hw.1

/-- Uniform guard bonus over all cyclic words, counting starts of an empty window. -/
def EmptyUpper (k D l : ℕ) (β u : ℝ) : Prop :=
  ∀ (p : ℕ) [NeZero p] (W : Finset (ZMod p)), CyclicFree k D p W →
    (W.card:ℝ)+β*(univ.filter fun j : ZMod p => window W l j=∅).card≤(p:ℝ)*u

/-- The D mandatory zeros contribute D-l+1 empty windows, independently of
the unknown unrestricted cap size or the positions of its sites. -/
theorem empty_bound {k D n l : ℕ} {β u : ℝ} (hk : 0<k) (hl : 0<l)
    (cut : l≤D) (hb : 0≤β) (upper : EmptyUpper k D l β u) :
    (r k n:ℝ)+β*(D-l+1:ℕ)≤(n+D:ℕ)*u := by
  obtain ⟨A,fit,free,card⟩ := r_spec hk n
  let _ : NeZero (n+D) := ⟨by omega⟩
  let W := A.image fun x : ℕ => (x:ZMod (n+D))
  have hw : CyclicFree k D (n+D) W ∧ W.card=A.card :=
    repeat_image (by omega) fit (fun a d _ terms => free a d terms)
  have hmark : D-l+1≤(univ.filter fun j : ZMod (n+D) => window W l j=∅).card := by
    rw [←card_range (D-l+1)]
    apply card_le_card_of_injOn (fun j : ℕ => ((n+j:ℕ):ZMod (n+D)))
    · intro j hj
      have ix := mem_range.mp hj
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hh,hsite⟩ := mem_filter.mp hi
      have ii := mem_range.mp hh
      obtain ⟨a,ha,he⟩ := mem_image.mp hsite
      have ia := mem_range.mp (fit ha)
      change (a:ZMod (n+D))=↑(n+j)+(i:ZMod (n+D)) at he
      rw [←Nat.cast_add] at he
      have val := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt (show a<n+D by omega),
          ZMod.val_natCast_of_lt (show n+j+i<n+D by omega)] at val
      omega
    · intro x hx y hy eqn
      have ix := mem_range.mp hx
      have iy := mem_range.mp hy
      have vx := congrArg ZMod.val eqn
      rw [ZMod.val_natCast_of_lt (show n+x<n+D by omega),
          ZMod.val_natCast_of_lt (show n+y<n+D by omega)] at vx
      omega
  calc
    (r k n:ℝ)+β*(D-l+1:ℕ) ≤ (W.card:ℝ)+β*(univ.filter fun j : ZMod (n+D) => window W l j=∅).card := by
      rw [hw.2,card]; gcongr
    _ ≤ (n+D:ℕ)*u := upper _ _ hw.1

/-- The two-cutoff counting estimate once a cyclic word has been split at its
long zero runs. Here m gives the lengths between compressed guards, loss is the
smaller-cutoff deficit per block, and the count hypothesis includes the cost
of contracting zero runs longer than the larger cutoff. -/
theorem joint_deficit {ι : Type*} (I : Finset ι) (m loss : ι → ℝ)
    {p s d M z e f R δ : ℝ} (hp : 0<p) (hs : 0≤s) (hd : 0<d)
    (hm : 0<M+s) (hδ : 0≤δ) (nonneg : ∀i∈I, 0≤loss i)
    (length_nonneg : ∀i∈I, 0≤m i+s)
    (short : ∀i∈I, m i≤M → δ*s≤loss i)
    (count : (z-e/R)*p≤d*I.card)
    (lengths : (∑i∈I,(m i+s))=(1-z)*p)
    (total : (∑i∈I,loss i)=f*p) :
    δ*s*((z-e/R)/d-(1-z)/(M+s))≤f := by
  have ds : 0≤δ*s := mul_nonneg hδ hs
  have rate : 0≤δ*s/(M+s) := div_nonneg ds hm.le
  have scale : δ*s/(M+s)*(M+s)=δ*s := div_mul_cancel₀ _ hm.ne'
  have per (i : ι) (hi : i∈I) : δ*s≤loss i+δ*s/(M+s)*(m i+s) := by
    by_cases ok : m i≤M
    · exact (short i hi ok).trans (le_add_of_nonneg_right (mul_nonneg rate (length_nonneg i hi)))
    · have mul := mul_le_mul_of_nonneg_left (show M+s≤m i+s by linarith) rate
      rw [scale] at mul
      linarith [nonneg i hi]
  have sum := sum_le_sum per
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum,total,lengths] at sum
  have lower : (z-e/R)/d*p≤(I.card:ℝ) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hd]
    linarith
  have pay := mul_le_mul_of_nonneg_right lower ds
  apply le_of_mul_le_mul_right (a:=p) _ hp
  calc
    δ*s*((z-e/R)/d-(1-z)/(M+s))*p =
        (z-e/R)/d*p*(δ*s)-(δ*s/(M+s))*((1-z)*p) := by ring
    _ ≤ f*p := by linarith

end Erdos142WindowPressure
