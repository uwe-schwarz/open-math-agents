import Erdos142CarryPalette

/-! Unit-defect mass of a single law is covered by two opposite digit-insertion phases. -/
namespace Erdos142OppositePhases
open Erdos142CarryPalette Erdos142InsertedDigit Finset

def lifts (q s : ℕ) (X : Fin 3→ℕ) : Prop :=
  ∃ b : Fin 3→Fin 2, place q s (X 0) (b 0)+place q s (X 2) (b 2)=
    2*place q s (X 1) (b 1)

private lemma half {q : ℕ} (hq : 0<q) (x s : ℕ) :
    (2*((x+s)%q)<q ∨ 2*((x+(s+q/2))%q)<q) ∧
    (q≤2*((x+s)%q)+1 ∨ q≤2*((x+(s+q/2))%q)+1) := by
  let r := (x+s)%q
  have rlt : r<q := Nat.mod_lt _ hq
  have hlt : q/2<q := by omega
  have eq : (x+(s+q/2))%q=(r+q/2)%q := by
    dsimp [r]; rw [←Nat.add_assoc,Nat.mod_add_mod]
  rw [eq]
  change (2*r<q ∨ 2*((r+q/2)%q)<q) ∧
    (q≤2*r+1 ∨ q≤2*((r+q/2)%q)+1)
  by_cases e : r+q/2<q
  · rw [Nat.mod_eq_of_lt e]; omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega

private lemma at_phase {q : ℕ} (hq : 0<q) (s : ℕ) (X : Fin 3→ℕ) (d : ℤ)
    (dx : diff (fun i=>(X i:ℤ))=q*d)
    (ok : (d=1 ∧ 2*((X 1+s)%q)<q) ∨ (d= -1 ∧ q≤2*((X 1+s)%q)+1)) : lifts q s X := by
  let b (i : Fin 3) : ℤ := ((X i+s)/q:ℕ)
  let r (i : Fin 3) : ℤ := ((X i+s)%q:ℕ)
  have form (i : Fin 3) : (q:ℤ)*b i+r i=X i+s := by
    dsimp [b,r]; exact_mod_cast Nat.div_add_mod (X i+s) q
  let v := d-diff b
  have rv : diff r=q*v := by
    dsimp [v,diff]; unfold diff at dx; linear_combination dx - 2*form 1 + form 0 + form 2
  have pos : (0:ℤ)<q := by exact_mod_cast hq
  have rn (i : Fin 3) : 0≤r i ∧ r i<q :=
    ⟨Int.natCast_nonneg _,by dsimp [r]; exact_mod_cast Nat.mod_lt _ hq⟩
  have r0:=rn 0; have r1:=rn 1; have r2:=rn 2
  have bd : -2*(q:ℤ)<diff r ∧ diff r<2*q := by unfold diff; omega
  have small : -1≤v ∧ v≤1 := by
    constructor
    · by_contra! h
      have := mul_le_mul_of_nonneg_left (show v≤ -2 by omega) pos.le
      nlinarith only [this,rv,bd.1]
    · by_contra! h
      have := mul_le_mul_of_nonneg_left (show 2≤v by omega) pos.le
      nlinarith only [this,rv,bd.2]
  apply compatible hq s X d v dx rv
  · rcases ok with ⟨rfl,lo⟩|⟨rfl,_⟩
    · have lo' : 2*r 1<q := by dsimp [r]; exact_mod_cast lo
      by_contra! h
      have vm : v= -1 := by omega
      rw [vm,mul_neg_one] at rv
      unfold diff at rv; omega
    · omega
  · rcases ok with ⟨rfl,_⟩|⟨rfl,hi⟩
    · omega
    · have hi' : (q:ℤ)≤2*r 1+1 := by dsimp [r]; exact_mod_cast hi
      by_contra! h
      have vm : v=1 := by omega
      rw [vm,mul_one] at rv
      unfold diff at rv; omega

theorem either_phase {q : ℕ} (hq : 0<q) (s : ℕ) (X : Fin 3→ℕ)
    (unit : |diff (fun i=>(X i:ℤ))|=q) : lifts q s X ∨ lifts q (s+q/2) X := by
  have ps := half hq (X 1) s
  rcases le_total 0 (diff (fun i=>(X i:ℤ))) with sign|sign
  · rw [abs_of_nonneg sign] at unit
    have eq : diff (fun i=>(X i:ℤ))=q*(1:ℤ) := by simpa using unit
    rcases ps.1 with h|h
    · exact Or.inl (at_phase hq s X 1 eq (Or.inl ⟨rfl,h⟩))
    · exact Or.inr (at_phase hq _ X 1 eq (Or.inl ⟨rfl,h⟩))
  · rw [abs_of_nonpos sign] at unit
    have eq : diff (fun i=>(X i:ℤ))=q*(-1:ℤ) := by omega
    rcases ps.2 with h|h
    · exact Or.inl (at_phase hq s X (-1) eq (Or.inr ⟨rfl,h⟩))
    · exact Or.inr (at_phase hq _ X (-1) eq (Or.inr ⟨rfl,h⟩))

/-- The same weights are kept at both phases; no combination of different
signed or diffuse laws is needed. -/
theorem mass {ι : Type*} (I : Finset ι) (X : ι→Fin 3→ℕ) (w : ι→ℝ)
    (hw : ∀i∈I,0≤w i) {q : ℕ} (hq : 0<q) (s : ℕ) :
    let unit := fun i=>|diff (fun j=>(X i j:ℤ))|=(q:ℤ)
    let hit := fun t i=>unit i ∧ lifts q t (X i)
    open scoped Classical in
    (∑i∈I,if unit i then w i else 0) ≤
      (∑i∈I,if hit s i then w i else 0)+(∑i∈I,if hit (s+q/2) i then w i else 0) := by
  classical
  dsimp only
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases he : |diff (fun j=>(X i j:ℤ))|=(q:ℤ)
  · rcases either_phase hq s (X i) he with h|h <;> simp [he,h]
    all_goals split_ifs <;> linarith [hw i hi]
  · simp [he]

/-- Moving slots by even blocks leaves the endpoint height parity as the
only obstruction to forming an unaligned unit midpoint. The three sources
must be distinct for these moves to be available independently. -/
def evenSlot (q s x : ℕ) (height : ℤ) (n : ℕ) : ℤ :=
  (place q s x 0:ℤ)+q*(height+2*n)

theorem hybrid {q s : ℕ} (hq : 0<q) (X : Fin 3→ℕ) {d : ℤ}
    (sign : d=1 ∨ d= -1) (old : diff (fun i=>(X i:ℤ))=q*d)
    (unaligned : diff (fun i=>(((X i+s)%q:ℕ):ℤ))= -(q*d)) (i j k : ℤ) :
    (∃ n m l : ℕ, evenSlot q s (X 0) i n + evenSlot q s (X 2) k l =
      2*evenSlot q s (X 1) j m) ↔ Odd (i+k) := by
  have rep (v : Fin 3) : (place q s (X v) 0:ℤ)=2*(X v)+s-(((X v+s)%q:ℕ):ℤ) := by
    have hd : (q:ℤ)*(((X v+s)/q:ℕ):ℤ)+(((X v+s)%q:ℕ):ℤ)=X v+s :=
      by exact_mod_cast Nat.div_add_mod (X v+s) q
    simp only [place,Fin.val_zero,Nat.add_zero,Nat.cast_add,Nat.cast_mul]
    linear_combination hd
  have base : (place q s (X 0) 0:ℤ)+(place q s (X 2) 0:ℤ)-2*(place q s (X 1) 0:ℤ)=q*(3*d) := by
    rw [rep,rep,rep]
    unfold diff at old unaligned
    linear_combination 2*old-unaligned
  have nz : (q:ℤ)≠0 := by exact_mod_cast Nat.ne_of_gt hq
  have cond (n m l : ℕ) : (evenSlot q s (X 0) i n + evenSlot q s (X 2) k l =
      2*evenSlot q s (X 1) j m) ↔ 3*d+i+k-2*j+2*(n:ℤ)+2*l-4*m=0 := by
    unfold evenSlot
    constructor
    · intro h
      apply (mul_eq_zero.mp (show (q:ℤ)*(3*d+i+k-2*j+2*(n:ℤ)+2*l-4*m)=0 by
        linear_combination h-base)).resolve_left nz
    · intro h
      linear_combination base+(q:ℤ)*h
  constructor
  · rintro ⟨n,m,l,mid⟩
    have h := (cond n m l).mp mid
    refine ⟨(i+k-1)/2,?_⟩
    rcases sign with rfl|rfl <;> omega
  · rintro ⟨a,ha⟩
    have ev : ∃ t : ℤ, 3*d+i+k-2*j=2*t := by
      rcases sign with rfl|rfl
      · exact ⟨a-j+2,by omega⟩
      · exact ⟨a-j-1,by omega⟩
    obtain ⟨t,ht⟩ := ev
    by_cases non : 0≤t
    · exact ⟨t.toNat,t.toNat,0,(cond _ _ _).mpr (by rw [ht]; omega)⟩
    · exact ⟨(-t).toNat,0,0,(cond _ _ _).mpr (by rw [ht]; omega)⟩

end Erdos142OppositePhases
