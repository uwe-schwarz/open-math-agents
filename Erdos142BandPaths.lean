import Erdos142LiftGrid

/-! An interval certificate for a lifted circle mask. During a search, every pair of
observed bands cuts down the possible interval of common differences. -/

namespace Erdos142BandPaths
open Erdos142LiftGrid

structure Slope where
  num : ℤ
  den : ℕ
  deriving Repr

private def below (a b : Slope) : Bool := decide (a.num*b.den<b.num*a.den)

private def lower (a b : Slope) := if below a b then b else a
private def upper (a b : Slope) := if below a b then a else b

structure Row where
  time : ℕ
  lo : ℕ
  hi : ℕ
  tag : ℤ
  deriving Repr

private def tighten (z : Row) : List Row → Slope × Slope → Slope × Slope
  | [], s => s
  | r::rs, (l,h) =>
    let dt := z.time-r.time
    tighten z rs (lower l ⟨(z.lo:ℤ)-r.hi,dt⟩,upper h ⟨(z.hi:ℤ)-r.lo,dt⟩)

private def straight (rows : List Row) :=
  rows.all fun a => rows.all fun b => rows.all fun c =>
    decide (a.time+1=b.time ∧ a.time+2=c.time → a.tag+c.tag=2*b.tag)

private def extend (M q j w : ℕ) (r : Run) : Row :=
  ⟨j,r.lo+q*w,r.hi+q*w,(r.tag:ℤ)-(M:ℤ)*w⟩

private def visit (q M : ℕ) (runs : List Run) :
    ℕ → ℕ → ℕ → List Row → Slope × Slope → Bool
  | 0,_,_,rows,_ => straight rows
  | n+1,j,last,rows,range =>
    runs.all fun r => (if j=0 then [0] else [last,last+1]).all fun w =>
      let z := extend M q j w r
      let bounds := tighten z rows range
      !below bounds.1 bounds.2 || visit q M runs n (j+1) w (z::rows) bounds

def check (L q M : ℕ) (runs : List Run) : Bool :=
  visit q M runs L 0 0 [] (⟨0,1⟩,⟨q,1⟩)

/-- Separate certificates for each possible first pair of bands limit memory during kernel reduction. -/
def branch (n q M : ℕ) (runs : List Run) (a b : Run) (w : ℕ) : Bool :=
  let r := extend M q 0 0 a
  let z := extend M q 1 w b
  let s := tighten z [r] (⟨0,1⟩,⟨q,1⟩)
  !below s.1 s.2 || visit q M runs n 2 w [z,r] s

theorem check_of_branches {n q M : ℕ} {runs : List Run} (hq : 0<q)
    (hs : ∀a∈runs, ∀b∈runs, ∀w∈[0,1], branch n q M runs a b w=true) :
    check (n+2) q M runs=true := by
  have pos : below ⟨0,1⟩ ⟨q,1⟩=true := by simp [below,hq]
  simp only [check,visit,List.all_eq_true]
  intro a ha w hw
  have e : w=0 := by simpa using hw
  subst w
  simp only [tighten,pos,Bool.not_true,Bool.false_or,List.all_eq_true]
  intro b hb w hw
  exact hs a ha b hb w (by simpa using hw)

private def Fits (v A B : ℕ) (r : Row) : Prop :=
  v*r.lo≤A+r.time*B ∧ A+r.time*B<v*r.hi

private def Inside (v B : ℕ) (s : Slope × Slope) : Prop :=
  0<s.1.den ∧ 0<s.2.den ∧ s.1.num*v<(B:ℤ)*s.1.den ∧ (B:ℤ)*s.2.den<s.2.num*v

private theorem still_inside {v A B : ℕ} (z : Row) {rows : List Row} (bounds : Slope × Slope)
    (fit : Fits v A B z) (prev : ∀r∈rows, Fits v A B r ∧ r.time<z.time)
    (sb : Inside v B bounds) : Inside v B (tighten z rows bounds) := by
  induction rows generalizing bounds with
  | nil => exact sb
  | cons r rs ih =>
    obtain ⟨fr,tr⟩ := prev r (by simp)
    obtain ⟨lz,uz⟩ := fit
    obtain ⟨lr,ur⟩ := fr
    have d : 0<z.time-r.time := Nat.sub_pos_of_lt tr
    have dt : ((z.time-r.time:ℕ):ℤ)=(z.time:ℤ)-r.time := Int.ofNat_sub tr.le
    have lz' : (v:ℤ)*z.lo≤A+(z.time:ℤ)*B := by exact_mod_cast lz
    have uz' : (A:ℤ)+(z.time:ℤ)*B<v*z.hi := by exact_mod_cast uz
    have lr' : (v:ℤ)*r.lo≤A+(r.time:ℤ)*B := by exact_mod_cast lr
    have ur' : (A:ℤ)+(r.time:ℤ)*B<v*r.hi := by exact_mod_cast ur
    have left : ((z.lo:ℤ)-r.hi)*v<(B:ℤ)*(z.time-r.time:ℕ) := by rw [dt]; linarith
    have right : (B:ℤ)*(z.time-r.time:ℕ)<((z.hi:ℤ)-r.lo)*v := by rw [dt]; linarith
    apply ih _ (fun r hr => prev r (List.mem_cons_of_mem _ hr))
    rcases bounds with ⟨l,h⟩
    rcases sb with ⟨ld,hd,ls,hs⟩
    dsimp [Inside,lower,upper]
    split_ifs <;> exact ⟨by assumption,by assumption,by assumption,by assumption⟩

private theorem positive_length {v B : ℕ} {s : Slope × Slope} (hv : 0<v)
    (h : Inside v B s) : below s.1 s.2=true := by
  obtain ⟨dl,du,l,u⟩ := h
  have dl' : (0:ℤ)<s.1.den := by exact_mod_cast dl
  have du' : (0:ℤ)<s.2.den := by exact_mod_cast du
  have vp : (0:ℤ)<v := by exact_mod_cast hv
  have h1 := mul_lt_mul_of_pos_right l du'
  have h2 := mul_lt_mul_of_pos_right u dl'
  apply decide_eq_true
  apply (lt_of_mul_lt_mul_right (a:= (v:ℤ)))
  · nlinarith only [h1,h2]
  · exact vp.le

private theorem follows {L q M A B v : ℕ} {runs : List Run} (hv : 0<v)
    (R : ℕ→Run) (W : ℕ→ℕ) (hr : ∀j<L,R j∈runs) (zero : W 0=0)
    (walk : ∀j, W (j+1)=W j ∨ W (j+1)=W j+1)
    (fit : ∀j<L,Fits v A B (extend M q j (W j) (R j))) (n j last : ℕ) (rows : List Row)
    (s : Slope × Slope) (size : j+n=L) (old : j=0 ∨ last=W (j-1))
    (valid : visit q M runs n j last rows s=true) (sb : Inside v B s)
    (before : ∀r∈rows, Fits v A B r ∧ r.time<j)
    (seen : ∀i<j,extend M q i (W i) (R i)∈rows) :
    ∀i, i+2<L →
      (extend M q i (W i) (R i)).tag+(extend M q (i+2) (W (i+2)) (R (i+2))).tag =
      2*(extend M q (i+1) (W (i+1)) (R (i+1))).tag := by
  induction n generalizing j last rows s with
  | zero =>
    intro i hi
    rw [visit,straight,List.all_eq_true] at valid
    have u := List.all_eq_true.mp (valid _ (seen i (by omega))) _ (seen (i+1) (by omega))
    exact of_decide_eq_true (List.all_eq_true.mp u _ (seen (i+2) (by omega))) ⟨rfl,rfl⟩
  | succ n ih =>
    have jr : j<L := by omega
    let z := extend M q j (W j) (R j)
    have zs : W j ∈ (if j=0 then [0] else [last,last+1]) := by
      cases j with
      | zero => simp [zero]
      | succ i =>
        have eq : last=W i := by simpa using old
        simp [eq,walk i]
    have ps := still_inside z s (fit j jr) before sb
    have step := List.all_eq_true.mp (List.all_eq_true.mp valid _ (hr j jr)) _ zs
    change (!below (tighten z rows s).1 (tighten z rows s).2 || visit q M runs n (j+1) (W j) (z::rows) (tighten z rows s))=true at step
    simp only [positive_length hv ps,Bool.not_true,Bool.false_or] at step
    apply ih (j+1) (W j) (z::rows) (tighten z rows s) (by omega) (Or.inr (by simp)) step ps
    · intro r rr
      rcases List.mem_cons.mp rr with rfl|h
      · exact ⟨fit j jr,by simp [z,extend]⟩
      · exact ⟨(before r h).1,by linarith [(before r h).2]⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact List.mem_cons_of_mem _ (seen i h)
      · exact List.mem_cons_self

theorem of_check {L q M : ℕ} {J : Finset ℕ} {b : ℕ→ℕ} {runs : List Run}
    (cover : ∀i∈J, ∃r∈runs, r.lo ≤ i ∧ i < r.hi)
    (correct : ∀r∈runs,∀i∈Finset.Ico r.lo r.hi, b i=r.tag)
    (hc : check L q M runs=true) : Certificate L q M J b := by
  classical
  intro v A B hv vL aM bM hits j hj
  by_cases bz : B=0
  · subst B; simp [two_mul]
  let m := q*v
  have mp : 0<m := by dsimp [m]; omega
  let n (i : ℕ) := A+i*B
  let W (i : ℕ) := n i/m
  let loc (i : ℕ) := (n i%m)/v
  have choose (i : ℕ) (hi : i<L) : ∃r∈runs, r.lo ≤ loc i ∧ loc i < r.hi :=
    cover _ (hits i hi)
  let R (i : ℕ) := if hi : i<L then (choose i hi).choose else ⟨0,0,0⟩
  have data (i : ℕ) (hi : i<L) : R i∈runs ∧ (R i).lo≤loc i ∧ loc i<(R i).hi := by
    simpa only [R,dif_pos hi] using (choose i hi).choose_spec
  have w0 : W 0=0 := by simpa [W,n,m] using Nat.div_eq_of_lt aM
  have next (i : ℕ) : W (i+1)=W i ∨ W (i+1)=W i+1 := by
    have en : n (i+1)=n i+B := by dsimp [n]; ring
    change n (i+1)/m=n i/m ∨ n (i+1)/m=n i/m+1
    rw [en,Nat.add_div mp,Nat.div_eq_of_lt (show B<m from bM)]
    split_ifs <;> omega
  have fit (i : ℕ) (hi : i<L) : Fits v A B (extend M q i (W i) (R i)) := by
    obtain ⟨_,lo,hi⟩ := data i hi
    have l := (Nat.le_div_iff_mul_le hv).mp lo
    have h := (Nat.div_lt_iff_lt_mul hv).mp hi
    have eq : m*W i+n i%m=n i := Nat.div_add_mod .. 
    change v*((R i).lo+q*W i)≤n i ∧ n i<v*((R i).hi+q*W i)
    change q*v*W i+n i%m=n i at eq
    constructor <;> nlinarith only [l,h,eq]
  have start : Inside v B (⟨0,1⟩,⟨q,1⟩) := by
    dsimp [Inside]; push_cast; simp only [zero_mul,mul_one]
    exact ⟨by decide,by decide,by exact_mod_cast Nat.zero_lt_of_ne_zero bz,by exact_mod_cast bM⟩
  have diff := follows hv R W (fun i hi => (data i hi).1) w0 next fit L 0 0 [] _ (by simp)
    (Or.inl rfl) hc start (by simp) (by simp) j hj
  have decode (i : ℕ) (hi : i<L) :
      (value q M b v (n i):ℤ) = M*(n i:ℤ)+(m:ℤ)*(extend M q i (W i) (R i)).tag := by
    have c := correct _ (data i hi).1 (loc i) (Finset.mem_Ico.mpr (data i hi).2)
    change ((M*(n i%m)+m*b (loc i):ℕ):ℤ)=_
    rw [c]
    have eq : (m:ℤ)*(W i:ℕ)+(n i%m:ℕ)=n i := by exact_mod_cast Nat.div_add_mod (n i) m
    simp only [extend,Nat.cast_add,Nat.cast_mul]
    nlinarith only [congrArg ((M:ℤ)*·) eq]
  change value q M b v (n j)+value q M b v (n (j+2))=2*value q M b v (n (j+1))
  have nd (i : ℕ) : (n i:ℤ)=A+(i:ℤ)*B := by simp [n]
  apply Int.ofNat_inj.mp
  push_cast
  rw [decode _ (by omega),decode _ hj,decode _ (by omega),nd,nd,nd]
  push_cast
  nlinarith only [congrArg ((m:ℤ)*·) diff]

end Erdos142BandPaths
