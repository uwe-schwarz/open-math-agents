import Mathlib

/-! # Identifying an inserted binary digit after independent digit reflections

A second-difference path can be read with either orientation at each ordinary
digit. If it becomes zero by inserting a binary digit at two different cuts,
the uninserted signed paths already have zero second difference. -/
namespace Erdos142CarryCut

/-- Read the remaining digits in a mixed radix, from the least significant. -/
def value (base digit : ℕ→ℤ) (atPos : ℕ) : ℕ→ℤ
  | 0 => 0
  | n+1 => digit atPos+base atPos*value base digit (atPos+1) n

def orient (s : Bool) (a : ℤ) : ℤ := if s then -a else a

def bases (q : ℤ) (cut i : ℕ) : ℤ := if i=cut then 2 else q

def digits (a : ℕ→ℤ) (s : ℕ→Bool) (cut : ℕ) (b : ℤ) (i : ℕ) : ℤ :=
  if i<cut then orient (s i) (a i)
  else if i=cut then b else orient (s (i-1)) (a (i-1))

/-- The integer relation checked by inserting a binary second difference in an
ordinary reflected-radix word of length t. -/
def Accepted (q : ℤ) (t : ℕ) (a : ℕ→ℤ) (s : ℕ→Bool) (cut : ℕ) (b : ℤ) : Prop :=
  value (bases q cut) (digits a s cut b) 0 (t+1)=0

private theorem carries (n : ℕ) (base digit : ℕ→ℤ) (radix : ∀i<n,2≤base i)
    (digitBound : ∀i<n,|digit i|≤2*(base i-1)) (zero : value base digit 0 n=0) :
    ∃ c : ℕ→ℤ, c 0=0 ∧ c n=0 ∧ (∀i≤n, |c i|≤1) ∧
      (∀i<n, base i*c (i+1)=c i+digit i) := by
  let c (i : ℕ) := -value base digit i (n-i)
  have step (i : ℕ) (hi : i<n) : base i*c (i+1)=c i+digit i := by
    dsimp only [c]
    conv_rhs => rw [show n-i=(n-(i+1))+1 by omega, value]
    ring
  have start : c 0=0 := by simp [c,zero]
  refine ⟨c,start,by simp [c,value],?_,step⟩
  intro i hi
  induction i with
  | zero => simp [start]
  | succ i ih =>
    have j : i<n := by omega
    have h := abs_le.mp (ih (by omega))
    have a := abs_le.mp (digitBound i j)
    have b := radix i j
    have e := step i j
    apply abs_le.mpr
    constructor
    · by_contra! lt
      have bad := mul_le_mul_of_nonneg_left (show c (i+1)≤ -2 by omega) (by omega : 0≤base i)
      linarith
    · by_contra! lt
      have bad := mul_le_mul_of_nonneg_left (show 2≤c (i+1) by omega) (by omega : 0≤base i)
      linarith

private structure Diagram (q : ℤ) (t : ℕ) (a : ℕ→ℤ) (s : ℕ→Bool) (cut : ℕ) where
  before : ℕ→ℤ
  after : ℕ→ℤ
  start : before 0=0
  finish : after t=0
  leftBound : ∀i≤t, |before i|≤1
  rightBound : ∀i≤t, |after i|≤1
  regular : ∀i≤t, i≠cut → before i=after i
  binary : |2*after cut-before cut|≤2
  step : ∀i<t, q*before (i+1)-after i=orient (s i) (a i)

private theorem diagram {q : ℤ} {t cut : ℕ} {a : ℕ→ℤ} {s : ℕ→Bool} {b : ℤ}
    (hq : 3≤q) (hc : cut≤t) (ab : ∀i<t,|a i|≤2*(q-1)) (bb : |b|≤2)
    (ok : Accepted q t a s cut b) : Nonempty (Diagram q t a s cut) := by
  have radix (i : ℕ) (_ : i<t+1) : 2≤bases q cut i := by
    by_cases e : i=cut <;> simp [bases,e,hq.trans' (by decide : (2:ℤ)≤3)]
  have digitBound (i : ℕ) (hi : i<t+1) :
      |digits a s cut b i|≤2*(bases q cut i-1) := by
    by_cases lo : i<cut
    · have h := ab i (by omega)
      cases e : s i <;> simpa [digits,bases,orient,lo,ne_of_lt lo,e] using h
    · by_cases eq : i=cut
      · subst i
        simpa [digits,bases] using bb
      · have h := ab (i-1) (by omega)
        cases e : s (i-1) <;> simpa [digits,bases,orient,lo,eq,e] using h
  obtain ⟨c,start,finish,bounds,step⟩ := carries (t+1) _ _ radix digitBound ok
  let before (i : ℕ) := c (if i≤cut then i else i+1)
  let after (i : ℕ) := c (if i<cut then i else i+1)
  refine ⟨⟨before,after,by simpa [before] using start,
    by simpa [after,show ¬t<cut by omega] using finish,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    apply bounds
    split_ifs <;> omega
  · intro i hi
    apply bounds
    split_ifs <;> omega
  · intro i _ ne
    by_cases lo : i<cut <;> simp [before,after,lo,show (i≤cut)↔i<cut by omega]
  · have h := step cut (by omega)
    simp only [before,after,le_refl,ite_true,lt_self_iff_false,ite_false]
    simp [bases,digits] at h
    rw [show 2*c (cut+1)-c cut=b by linarith]
    exact bb
  · intro i hi
    by_cases lo : i<cut
    · have h := step i (by omega)
      simp [bases,digits,lo,ne_of_lt lo] at h
      simp only [before,after,show i+1≤cut by omega,lo,ite_true]
      linarith
    · have h := step (i+1) (by omega)
      have gt : cut < i+1 := by omega
      simp [bases,digits,not_lt_of_ge gt.le,ne_of_gt gt] at h
      simp only [before,after,not_le_of_gt gt,lo,ite_false]
      linarith

private theorem digit_unique {q u v u' v' : ℤ} (hq : 3≤q)
    (bound : |v|≤1) (bound' : |v'|≤1) (e : q*u-v=q*u'-v') : u=u' ∧ v=v' := by
  have b := abs_le.mp bound
  have b' := abs_le.mp bound'
  have delta : q*(u-u')=v-v' := by linear_combination e
  have h : u=u' := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · have bad := mul_le_mul_of_nonneg_left (show u-u'≤ -1 by omega) (by omega : 0≤q)
      linarith
    · have bad := mul_le_mul_of_nonneg_left (show 1≤u-u' by omega) (by omega : 0≤q)
      linarith
  exact ⟨h,by simpa [h] using e⟩

private theorem agree_digit {q : ℤ} {t l m : ℕ} {a : ℕ→ℤ} {s w : ℕ→Bool}
    (hq : 3≤q) (D : Diagram q t a s l) (E : Diagram q t a w m) {i : ℕ} (hi : i<t) :
    |D.before (i+1)|=|E.before (i+1)| ∧ |D.after i|=|E.after i| := by
  have d := D.step i hi
  have e := E.step i hi
  have b := D.rightBound i hi.le
  have b' := E.rightBound i hi.le
  by_cases signs : s i=w i
  · rw [signs,←e] at d
    obtain ⟨u,v⟩ := digit_unique hq b b' d
    simp [u,v]
  · have op : orient (s i) (a i) = -orient (w i) (a i) := by
      cases h : s i <;> cases j : w i <;> simp_all [orient]
    have d' : q*D.before (i+1)-D.after i=q*(-E.before (i+1))-(-E.after i) := by
      rw [d,op,←e];ring
    obtain ⟨u,v⟩ := digit_unique hq b (show |-E.after i|≤1 by simpa using b') d'
    simp [u,v]

private theorem remove_cut {q : ℤ} {t cut : ℕ} {a : ℕ→ℤ} {s : ℕ→Bool}
    (D : Diagram q t a s cut) (same : D.before cut=D.after cut) :
    value (fun _=>q) (fun i=>orient (s i) (a i)) 0 t=0 := by
  have equal (i) (hi : i≤t) : D.before i=D.after i := by
    by_cases e : i=cut
    · simpa [e] using same
    · exact D.regular i hi e
  have h (n i) (endHere : i+n=t) :
      value (fun _=>q) (fun j=>orient (s j) (a j)) i n = -D.before i := by
    induction n generalizing i with
    | zero =>
      have e : i=t := by omega
      simp [value,e,equal t le_rfl,D.finish]
    | succ n ih =>
      rw [value,ih (i+1) (by omega),←D.step i (by omega),←equal i (by omega)]
      ring
  simpa [D.start] using h t 0 (by simp)

/-- Acceptance at another insertion cut forces the uninserted signed
second difference to vanish, even when the other chart uses independent signs. -/
theorem already_zero {q : ℤ} {t l m : ℕ} {a : ℕ→ℤ} {s w : ℕ→Bool} {b c : ℤ}
    (hq : 3≤q) (hl : l≤t) (hm : m≤t) (ne : l≠m)
    (bounds : ∀i<t,|a i|≤2*(q-1)) (hb : |b|≤2) (hc : |c|≤2)
    (one : Accepted q t a s l b) (two : Accepted q t a w m c) :
    value (fun _=>q) (fun i=>orient (s i) (a i)) 0 t=0 := by
  obtain ⟨D⟩ := diagram hq hl bounds hb one
  obtain ⟨E⟩ := diagram hq hm bounds hc two
  have left : |D.before l|=|E.before l| := by
    cases l with
    | zero => simp [D.start,E.start]
    | succ l => exact (agree_digit hq D E (i:=l) (by omega)).1
  have right : |D.after l|=|E.after l| := by
    by_cases eq : l=t
    · simp [eq,D.finish,E.finish]
    · exact (agree_digit hq D E (i:=l) (by omega)).2
  have mag : |D.before l|=|D.after l| := by rw [left,right,E.regular l hl ne]
  have leftb := abs_le.mp (D.leftBound l hl)
  have rightb := abs_le.mp (D.rightBound l hl)
  have middle := abs_le.mp D.binary
  apply remove_cut D
  rcases abs_choice (D.before l) with u|u <;> rcases abs_choice (D.after l) with v|v <;> omega

private def code {q : ℤ} {t cut : ℕ} {s : ℕ→Bool} {a : ℕ→ℤ} (D : Diagram q t a s cut)
    (i : ℕ) : ℤ := orient (s (i-1)) (D.before i)-orient (s i) (D.after i)

private theorem code_value {q : ℤ} {t cut : ℕ} {s : ℕ→Bool} {a : ℕ→ℤ}
    (D : Diagram q t a s cut) : value (fun _=>q) a 0 t=value (fun _=>q) (code D) 0 (t+1) := by
  have identity (n i) (endHere : i+n=t) : value (fun _=>q) a i n=
      value (fun _=>q) (code D) i (n+1)-orient (s (i-1)) (D.before i) := by
    induction n generalizing i with
    | zero =>
      have e : i=t := by omega
      cases h : s t <;> simp [value,e,code,D.finish,orient,h]
    | succ n ih =>
      have d := D.step i (by omega)
      have equation : a i=q*orient (s i) (D.before (i+1))-orient (s i) (D.after i) := by
        cases h : s i <;> simp [orient,h] at d ⊢ <;> linarith
      conv_lhs => rw [value,ih (i+1) (by omega),(show i+1-1=i by omega),equation]
      conv_rhs => rw [value]
      unfold code
      ring
  have h := identity t 0 (by simp)
  cases e : s 0 <;> simpa [D.start,orient,e] using h

private theorem code_bound {q : ℤ} {t cut : ℕ} {s : ℕ→Bool} {a : ℕ→ℤ}
    (D : Diagram q t a s cut) (i) (hi : i≤t) : |code D i|≤2 := by
  have l := abs_le.mp (D.leftBound i hi)
  have r := abs_le.mp (D.rightBound i hi)
  cases e : s (i-1) <;> cases f : s i <;> simp only [code,e,f,orient,Bool.false_eq_true,
    ite_false,ite_true] <;> rw [abs_le] <;> omega

private theorem code_parity {q : ℤ} {t cut : ℕ} {s : ℕ→Bool} {a : ℕ→ℤ}
    (D : Diagram q t a s cut) (i) : code D i%2=(D.before i-D.after i)%2 := by
  cases e : s (i-1) <;> cases f : s i <;> simp only [code,e,f,orient,Bool.false_eq_true,
    ite_false,ite_true] <;> omega

private theorem unique_code (q : ℤ) (hq : 5≤q) (x y : ℕ→ℤ) (n i : ℕ)
    (bx : ∀j<n, |x (i+j)|≤2) (by' : ∀j<n, |y (i+j)|≤2)
    (e : value (fun _=>q) x i n=value (fun _=>q) y i n) : ∀j<n, x (i+j)=y (i+j) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have rx := abs_le.mp (bx 0 (by omega))
    have ry := abs_le.mp (by' 0 (by omega))
    simp only [Nat.add_zero] at rx ry
    let u := value (fun _=>q) x (i+1) n
    let v := value (fun _=>q) y (i+1) n
    change x i+q*u=y i+q*v at e
    have uv : u=v := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt|lt
      · have bad := mul_le_mul_of_nonneg_left (show u-v≤ -1 by omega) (by omega : 0≤q)
        linarith
      · have bad := mul_le_mul_of_nonneg_left (show 1≤u-v by omega) (by omega : 0≤q)
        linarith
    intro j hj
    cases j with
    | zero => simp only [Nat.add_zero]; rw [uv] at e; omega
    | succ j =>
      simpa only [Nat.add_right_comm i 1 j,Nat.add_assoc] using
        ih (i+1) (fun z hz=>by simpa only [Nat.add_right_comm i 1 z,Nat.add_assoc] using bx (z+1) (by omega))
          (fun z hz=>by simpa only [Nat.add_right_comm i 1 z,Nat.add_assoc] using by' (z+1) (by omega))
          uv j (by omega)

/-- The raw integer second difference determines the cut of a newly created
progression. This applies even to different digit paths and unrelated choices
of reflections, as long as their raw second differences agree. -/
theorem zero_of_same_raw_defect {q : ℤ} {t l m : ℕ} {a a' : ℕ→ℤ} {s w : ℕ→Bool} {b c : ℤ}
    (hq : 5≤q) (hl : l≤t) (hm : m≤t) (ne : l≠m)
    (ab : ∀i<t,|a i|≤2*(q-1)) (ab' : ∀i<t,|a' i|≤2*(q-1))
    (hb : |b|≤2) (hc : |c|≤2) (one : Accepted q t a s l b) (two : Accepted q t a' w m c)
    (same : value (fun _=>q) a 0 t = value (fun _=>q) a' 0 t) :
    value (fun _=>q) (fun i=>orient (s i) (a i)) 0 t=0 := by
  obtain ⟨D⟩ := diagram (by omega : 3≤q) hl ab hb one
  obtain ⟨E⟩ := diagram (by omega : 3≤q) hm ab' hc two
  rw [code_value D,code_value E] at same
  have codes := unique_code q hq (code D) (code E) (t+1) 0 (fun j hj => by
    simpa using code_bound D j (by omega)) (fun j hj => by simpa using code_bound E j (by omega))
    same l (by omega)
  simp only [Nat.zero_add] at codes
  have par : (D.before l-D.after l)%2=0 := by
    rw [←code_parity,codes,code_parity,E.regular l hl ne,sub_self,Int.zero_emod]
  have leftb := abs_le.mp (D.leftBound l hl)
  have rightb := abs_le.mp (D.rightBound l hl)
  have middle := abs_le.mp D.binary
  apply remove_cut D
  omega

/-- Reflect an ordinary digit of an integer word. -/
def reflected (q : ℕ) (s : ℕ→Bool) (x : ℕ→Fin q) (i : ℕ) : ℤ :=
  if s i then (q:ℤ)-1-(x i).val else (x i).val

def word (q t : ℕ) (s : ℕ→Bool) (x : ℕ→Fin q) : ℤ :=
  value (fun _=>q) (reflected q s x) 0 t

def marked (x : ℕ→ℤ) (cut : ℕ) (b : ℤ) (i : ℕ) : ℤ :=
  if i<cut then x i else if i=cut then b else x (i-1)

/-- Integer placement after digit reflections and insertion of a binary digit. -/
def place (q t : ℕ) (s : ℕ→Bool) (x : ℕ→Fin q) (cut : ℕ) (b : Fin 2) : ℤ :=
  value (bases q cut) (marked (reflected q s x) cut b.val) 0 (t+1)

private def defect (x y z : ℤ) := x+z-2*y

private theorem value_defect (base x y z : ℕ→ℤ) (i n : ℕ) :
    value base (fun j=>defect (x j) (y j) (z j)) i n =
      defect (value base x i n) (value base y i n) (value base z i n) := by
  induction n generalizing i with
  | zero => simp [value,defect]
  | succ n ih =>
    simp only [value]
    rw [ih]
    unfold defect
    ring

private theorem refl_defect (q : ℕ) (x y z : ℕ→Fin q) (s : ℕ→Bool) (i : ℕ) :
    orient (s i) (defect (x i).val (y i).val (z i).val) =
      defect (reflected q s x i) (reflected q s y i) (reflected q s z i) := by
  cases h : s i <;> simp [orient,reflected,defect,h]
  ring

private theorem accepted_of_midpoint (q t : ℕ) (x y z : ℕ→Fin q) (s : ℕ→Bool)
    (cut : ℕ) (u v w : Fin 2) (hit : place q t s x cut u+place q t s z cut w=2*place q t s y cut v) :
    Accepted q t (fun i => defect (x i).val (y i).val (z i).val) s cut (defect u.val v.val w.val) := by
  let dx := marked (reflected q s x) cut u.val
  let dy := marked (reflected q s y) cut v.val
  let dz := marked (reflected q s z) cut w.val
  have eq : digits (fun i => defect (x i).val (y i).val (z i).val) s cut (defect u.val v.val w.val) =
      fun i => defect (dx i) (dy i) (dz i) := by
    funext i
    by_cases lo : i<cut
    · simp only [digits,marked,dx,dy,dz,lo,ite_true,refl_defect]
    by_cases mid : i=cut
    · simp [dx,dy,dz,digits,marked,mid]
    · simp only [dx,dy,dz,digits,marked,lo,mid,ite_false,refl_defect]
  unfold Accepted
  rw [eq,value_defect]
  exact sub_eq_zero.mpr hit

/-- If the same three original words form a midpoint at two distinct cuts,
after potentially different coordinate reflections and bit assignments, they
already form a midpoint before insertion in each successful reflected chart. -/
theorem already_midpoint {q t l m : ℕ} (hq : 3≤q) (hl : l≤t) (hm : m≤t) (ne : l≠m)
    (x y z : ℕ→Fin q) (s s' : ℕ→Bool)
    (u v w u' v' w' : Fin 2)
    (one : place q t s x l u+place q t s z l w=2*place q t s y l v)
    (two : place q t s' x m u'+place q t s' z m w'=2*place q t s' y m v') :
    word q t s x + word q t s z = 2*word q t s y := by
  let a (i : ℕ) := defect (x i).val (y i).val (z i).val
  have ab (i : ℕ) (_ : i<t) : |a i|≤2*((q:ℤ)-1) := by
    have hx := (x i).isLt; have hy := (y i).isLt; have hz := (z i).isLt
    dsimp [a,defect]; rw [abs_le]; omega
  have bb (u v w : Fin 2) : |defect u.val v.val w.val|≤2 := by
    have hx := u.isLt; have hy := v.isLt; have hz := w.isLt
    dsimp [defect]; rw [abs_le]; omega
  have h := already_zero (q:=(q:ℤ)) (by exact_mod_cast hq) hl hm ne ab (bb u v w) (bb u' v' w')
    (accepted_of_midpoint q t x y z s l u v w one) (accepted_of_midpoint q t x y z s' m u' v' w' two)
  have eq : (fun i=>orient (s i) (a i)) =
      fun i=>defect (reflected q s x i) (reflected q s y i) (reflected q s z i) :=
    funext (refl_defect q x y z s)
  rw [eq,value_defect] at h
  exact sub_eq_zero.mp h

end Erdos142CarryCut
