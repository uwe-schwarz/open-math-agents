import Erdos142IndependentBands

/-! # Exact interpolation of interval inequalities on rational grids

Summing over residues of a fixed denominator makes a rationally placed
interval into its exact collection of integer slices. -/

namespace Erdos142RationalGrid
open Finset Erdos142General

/-- q times the linear interpolation of the interval maximum at n/q. -/
noncomputable def grid (k q n : ℕ) : ℕ :=
  ∑ j∈range q, r k ((n+j)/q)

theorem exact_mul (k : ℕ) {q : ℕ} (hq : 0<q) (n : ℕ) :
    grid k q (q*n)=q*r k n := by
  unfold grid
  calc _ = ∑ _j∈range q,r k n := by
          apply sum_congr rfl
          intro j hj
          rw [Nat.add_comm,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt (mem_range.mp hj),zero_add]
       _ = _ := by simp

@[simp] theorem one (k n : ℕ) : grid k 1 n=r k n := by simp [grid]

private theorem rotate {q : ℕ} (hq : 0<q) (x : ℕ) (f : ℕ→ℕ) :
    (∑j∈range q,f ((x+j)%q))=∑j∈range q,f j := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (Equiv.addRight (⟨x%q,Nat.mod_lt _ hq⟩:Fin q)) _ _
  intro i
  change f ((x+i.val)%q)=f ((i+(⟨x%q,Nat.mod_lt _ hq⟩:Fin q)).val)
  simp only [Fin.val_add,Nat.add_mod_mod,Nat.add_comm]

private theorem cut {q : ℕ} (hq : 0<q) (a w j : ℕ) :
    (a+w+j)/q=(a+j)/q+(w+(a+j)%q)/q := by
  calc
    _ = ((w+(a+j)%q)+q*((a+j)/q))/q := by
      congr 1
      have e := Nat.mod_add_div (a+j) q
      omega
    _ = _ := by rw [Nat.add_mul_div_left _ _ hq,Nat.add_comm]

theorem subadd {k q : ℕ} (hk : 0<k) (hq : 0<q) (a w : ℕ) :
    grid k q (a+w) ≤ grid k q a+grid k q w := by
  unfold grid
  calc _ ≤ ∑j∈range q,(r k ((a+j)/q)+r k ((w+(a+j)%q)/q)) := by
          apply sum_le_sum
          intro i _
          rw [cut hq a w i]
          exact r_add_le k _ _ hk
       _ = _ := by rw [sum_add_distrib,rotate hq a (fun t => r k ((w+t)/q))]

private theorem sum_blocks (f : ℕ→ℕ) (a b : ℕ) :
    (∑j∈range (a*b),f j)=∑i∈range a,∑j∈range b,f (i*b+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

private theorem nest (k n : ℕ) {p q : ℕ} (hq : 0<q) :
    (∑j∈range q,grid k p ((n+j)/q))=grid k (p*q) n := by
  unfold grid
  rw [sum_comm,sum_blocks (fun j => r k ((n+j)/(p*q))) p q]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  calc
    ((n+j)/q+i)/p = (((n+j)+q*i)/q)/p := by rw [Nat.add_mul_div_left _ _ hq]
    _ = (n+(i*q+j))/(p*q) := by rw [Nat.div_div_eq_div_mul,Nat.mul_comm q p]; congr 1; ring

private theorem rescale (k n q : ℕ) {p : ℕ} (hp : 0<p) :
    grid k (p*q) (p*n)=p*grid k q n := by
  unfold grid
  rw [show p*q=q*p by ring,sum_blocks,mul_sum]
  apply sum_congr rfl
  intro i _
  calc _ = ∑_j∈range p,r k ((n+i)/q) := by
          apply sum_congr rfl
          intro j hj
          congr 1
          calc
            (p*n+(i*p+j))/(q*p) = ((j+p*(n+i))/p)/q := by
              rw [Nat.div_div_eq_div_mul,Nat.mul_comm p q]; congr 1; ring
            _ = _ := by rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (mem_range.mp hj),zero_add]
       _ = _ := by simp

theorem eq_rowEstimate (k n : ℕ) {q : ℕ} (hq : 0<q) :
    grid k q n=Erdos142PrimeDilation.rowEstimate k q n := by
  unfold grid Erdos142PrimeDilation.rowEstimate
  rw [←sum_range_reflect (fun j => r k ((n+j)/q))]
  apply sum_congr rfl
  intro i hi
  have il := mem_range.mp hi
  have li : q-1-i<q := by omega
  rw [Nat.add_div hq,Nat.mod_eq_of_lt li,Nat.div_eq_of_lt li,Nat.add_zero]
  by_cases h : i<n%q
  · rw [ite_eq_left h,ite_eq_left (by omega : q≤n%q+(q-1-i))]
  · rw [ite_eq_right h,ite_eq_right (by omega : ¬q≤n%q+(q-1-i))]

theorem prime {k p q : ℕ} (hp : p.Prime) (pk : p≤k) (hq : 0<q) (n : ℕ) :
    (p-1)*grid k q n≤grid k q (p*n) := by
  have core (b : ℕ) : (p-1)*grid k p b≤p*r k b := by
    rw [eq_rowEstimate k b hp.pos]
    simpa using Erdos142PrimeDilation.row_lower (k:=k) (N:=b) hp pk 1
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  calc p*((p-1)*grid k q n) = (p-1)*grid k (p*q) (p*n) := by rw [rescale k n q hp.pos]; ring
       _ = ∑j∈range q,(p-1)*grid k p ((p*n+j)/q) := by rw [←nest k (p*n) hq,mul_sum]
       _ ≤ ∑j∈range q,p*r k ((p*n+j)/q) := sum_le_sum (fun _ _ => core _)
       _ = _ := by rw [←mul_sum,grid]

/-- A finite chart permitting only monochromatic l-term progressions
stays valid after averaging all residue slices of denominator q. -/
theorem pack {k l m N q : ℕ} (ll : 2≤l) (lk : l≤k) (hq : 0<q) (lo w : Fin m → ℕ)
    (fit : ∀ i, lo i+w i≤N)
    (apart : ∀i j, i≠j → lo i+w i≤lo j ∨ lo j+w j≤lo i)
    (one : ∀ a d : ℕ, (∀ t<l, ∃i, lo i≤a+t*d ∧ a+t*d<lo i+w i) →
      ∃i, ∀t<l, lo i≤a+t*d ∧ a+t*d<lo i+w i) :
    ∑i : Fin m,grid k q (w i) ≤ grid k q N := by
  classical
  let L (b : ℕ) (i : Fin m) := (lo i+b)/q
  let W (b : ℕ) (i : Fin m) := (w i+(lo i+b)%q)/q
  have right (b : ℕ) (i : Fin m) : L b i+W b i=(lo i+w i+b)/q := (cut hq ..).symm
  have claim (b : ℕ) (hb : b<q) : ∑i : Fin m,r k (W b i) ≤ r k ((N+b)/q) := by
    let shift := q-1-b
    have rest (v y : ℕ) : (v+b)/q≤y ↔ v≤q*y+shift := by
      rw [Nat.div_le_iff_le_mul hq,Nat.mul_comm y q]
      dsimp [shift]
      omega
    have band (v) (i : Fin m) :
        (L b i≤v ∧ v<L b i+W b i) ↔ (lo i≤q*v+shift ∧ q*v+shift<lo i+w i) := by
      rw [right]
      change ((lo i+b)/q≤v ∧ v<(lo i+w i+b)/q) ↔ _
      have e := rest (lo i+w i) v
      rw [rest]
      omega
    apply Erdos142IndependentBands.pack ll lk (L b) (W b)
    · intro i; rw [right]; exact Nat.div_le_div_right (Nat.add_le_add_right (fit i) b)
    · intro i j ne
      rw [right,right]
      rcases apart i j ne with h|h
      · exact Or.inl (Nat.div_le_div_right (Nat.add_le_add_right h b))
      · exact Or.inr (Nat.div_le_div_right (Nat.add_le_add_right h b))
    · intro a d source
      have ident (t : ℕ) : q*(a+t*d)+shift = (q*a+shift)+t*(q*d) := by ring
      obtain ⟨i,all⟩ := one (q*a+shift) (q*d) (fun t ht => by
        obtain ⟨i,hi⟩ := source t ht
        exact ⟨i,ident t ▸ (band _ i).mp hi⟩)
      exact ⟨i,fun t ht => (band _ i).mpr ((ident t).symm ▸ all t ht)⟩
  have swap (i : Fin m) : grid k q (w i) = ∑b∈range q,r k (W b i) :=
    (rotate hq (lo i) (fun u => r k ((w i+u)/q))).symm
  simp_rw [swap]
  rw [sum_comm]
  exact sum_le_sum (fun b hb => claim b (mem_range.mp hb))

private theorem total_width {q : ℕ} (hq : 0<q) (n : ℕ) :
    (∑b∈range q,(n+b)/q)=n := by
  have unit : (∑b∈range q,(1+b)/q)=1 := by
    cases q with
    | zero => omega
    | succ q =>
      rw [sum_range_succ]
      have first : (∑b∈range q,(1+b)/(q+1))=0 := by
        apply sum_eq_zero
        intro b hb
        exact Nat.div_eq_of_lt (by have := mem_range.mp hb; omega)
      rw [first,zero_add,Nat.add_comm 1 q,Nat.div_self (by omega)]
  induction n with
  | zero =>
    apply sum_eq_zero
    intro b hb
    simpa only [zero_add] using Nat.div_eq_of_lt (mem_range.mp hb)
  | succ n ih =>
    simp_rw [cut hq n 1]
    rw [sum_add_distrib,rotate hq n (fun t => (1+t)/q),ih,unit]

private theorem short_le_grid {k q : ℕ} (hk : 2≤k) (hq : 0<q) (w : ℕ) :
    min w ((k-1)*q)≤grid k q w := by
  let u := min w ((k-1)*q)
  have low {z : ℕ} (hz : z<k) : z≤r k z := by
    have free : APFree k (range z) := by
      intro a d terms
      have last := mem_range.mp (terms (k-1) (by omega))
      by_contra ne
      have m := Nat.le_mul_of_pos_right (k-1) (Nat.pos_of_ne_zero ne)
      omega
    simpa using le_r (Subset.rfl : range z⊆range z) free
  change u≤∑b∈range q,r k ((w+b)/q)
  rw [←total_width hq u]
  apply sum_le_sum
  intro b hb
  have bl := mem_range.mp hb
  have ul : u≤(k-1)*q := min_le_right .. 
  have h : (u+b)/q≤k-1 := (Nat.div_le_iff_le_mul hq).mpr (by omega)
  exact (low (by omega)).trans (r_mono k (Nat.div_le_div_right (Nat.add_le_add_right (min_le_left ..) b)))

/-- At every stride q each independent band provides up to (k−1)q sites
to the sum over unconstrained short slices. -/
theorem short_width_profile {k l m N q : ℕ} (ll : 2≤l) (lk : l≤k) (hq : 0<q) (lo w : Fin m → ℕ)
    (fit : ∀ i, lo i+w i≤N)
    (apart : ∀i j, i≠j → lo i+w i≤lo j ∨ lo j+w j≤lo i)
    (one : ∀ a d : ℕ, (∀ t<l, ∃i, lo i≤a+t*d ∧ a+t*d<lo i+w i) →
      ∃i, ∀t<l, lo i≤a+t*d ∧ a+t*d<lo i+w i) :
    ∑i : Fin m,min (w i) ((k-1)*q) ≤ grid k q N :=
  (sum_le_sum (fun i _ => short_le_grid (ll.trans lk) hq (w i))).trans
    (pack ll lk hq lo w fit apart one)

/-- Dividing by q bounds the count of wide components plus the total
normalized width of narrower components. -/
theorem width_profile {k l m N q : ℕ} (ll : 2≤l) (lk : l≤k) (hq : 0<q) (lo w : Fin m → ℕ)
    (fit : ∀ i, lo i+w i≤N)
    (apart : ∀i j, i≠j → lo i+w i≤lo j ∨ lo j+w j≤lo i)
    (one : ∀ a d : ℕ, (∀ t<l, ∃i, lo i≤a+t*d ∧ a+t*d<lo i+w i) →
      ∃i, ∀t<l, lo i≤a+t*d ∧ a+t*d<lo i+w i) :
    ∑i : Fin m,min (w i) q ≤ grid k q N := by
  have larger : q≤(k-1)*q := Nat.le_mul_of_pos_left q (by omega)
  exact (sum_le_sum (fun i _ => min_le_min_left (w i) larger)).trans
    (short_width_profile ll lk hq lo w fit apart one)

/-- Two independent bands with crossing capacities i and j. -/
theorem two {k q u v g i j : ℕ} (hq : 0<q) (kpos : 2≤k) (fits : i+j<k)
    (hu : u ≤ i * (g+1)) (hv : v ≤ j * (g+1)) :
    grid k q u+grid k q v ≤ grid k q (u+v+g) := by
  let L : Fin 2 → ℕ := ![0,u+g]
  let W : Fin 2 → ℕ := ![u,v]
  have fit (n : Fin 2) : L n+W n≤u+v+g := by fin_cases n <;> simp [L,W] <;> omega
  have apart (n m : Fin 2) (ne : n≠m) : L n+W n≤L m ∨ L m+W m≤L n := by
    fin_cases n <;> fin_cases m <;> simp_all [L,W]
  have one (a d : ℕ) (occ : ∀t<k,∃n,L n≤a+t*d ∧ a+t*d<L n+W n) :
      ∃n,∀t<k,L n≤a+t*d ∧ a+t*d<L n+W n := by
    have atSite (t : ℕ) (ht : t<k) : a+t*d<u ∨ (u+g≤a+t*d ∧ a+t*d<u+g+v) := by
      obtain ⟨n,h⟩ := occ t ht
      fin_cases n <;> simp [L,W] at h <;> omega
    by_cases ar : u+g≤a
    · refine ⟨1,fun t ht=>?_⟩
      have hh := atSite t ht
      simp [L,W]; omega
    · have start := atSite 0 (by omega)
      simp only [Nat.zero_mul,Nat.add_zero] at start
      by_cases sm : d≤g
      · refine ⟨0,fun t ht=>?_⟩
        simp [L,W]
        induction t with
        | zero => simp; omega
        | succ t ih =>
          have prev := ih (by omega)
          have curr := atSite (t+1) ht
          rw [Nat.succ_mul] at curr ⊢
          omega
      · have fst := hu.trans (Nat.mul_le_mul_left i (show g+1≤d by omega))
        have snd := hv.trans (Nat.mul_le_mul_left j (show g+1≤d by omega))
        have mid := atSite i (by omega)
        have last := atSite (i+j) fits
        rw [Nat.add_mul] at last
        omega
  simpa [W,Fin.sum_univ_succ] using pack kpos le_rfl hq L W fit apart one

end Erdos142RationalGrid
