import Erdos142BipartiteTransport

/-! Pack partial permutation matrices while imposing a common output
capacity. The bound on each round may depend on the size of the excluded
output set. -/
namespace Erdos142BoundedTransport
open Finset
open scoped Classical
variable {X G : Type*} [Fintype X] [Fintype G] [DecidableEq G]

def hist (op : X→X→G) (W : X→X→ℕ) (g : G) : ℕ :=
  ∑ x, ∑ y, if op x y=g then W x y else 0

theorem hist_sum (op : X→X→G) (W : X→X→ℕ) :
    ∑ g, hist op W g = ∑ x, ∑ y, W x y := by
  classical
  simp only [hist]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp

omit [Fintype G] in
theorem hist_add (op : X→X→G) (V W : X→X→ℕ) (g : G) :
    hist op (fun x y => V x y+W x y) g=hist op V g+hist op W g := by
  simp [hist,ite_add_zero,sum_add_distrib]

omit [Fintype G] in
theorem hist_le_total (op : X→X→G) (W : X→X→ℕ) (g : G) :
    hist op W g ≤ ∑ x, ∑ y, W x y := by
  unfold hist
  exact sum_le_sum (fun x _ => sum_le_sum (fun y _ => by split_ifs <;> omega))

/-- A common matrix for all outputs simultaneously. The missing mass is
at most the number of rounds times the per-round avoidance error. -/
theorem pack (op : X→X→G) {rounds t K : ℕ} (ht : 0<t) (hx : 0<Fintype.card X)
    (avoid : ∀ T : Finset G, T.card≤rounds/t →
      ∃ σ : Equiv.Perm X, (univ.filter (fun x => op x (σ x)∈T)).card≤K) :
    ∃ W : X→X→ℕ, (∀ x, (∑y,W x y)≤rounds) ∧ (∀ y, (∑x,W x y)≤rounds) ∧
      rounds*Fintype.card X ≤ (∑x, ∑y,W x y)+rounds*K ∧
      ∀ g, hist op W g ≤ (t+1)*Fintype.card X := by
  classical
  let a := Fintype.card X
  have loop (i : ℕ) (hi : i≤rounds) :
      ∃ W : X→X→ℕ, (∀ x, (∑y,W x y)≤ i) ∧ (∀ y, (∑x,W x y)≤ i) ∧
        i*a ≤ (∑x, ∑y,W x y)+i*K ∧ ∀ g, hist op W g ≤ (t+1)*a := by
    induction i with
    | zero => exact ⟨fun _ _=>0,by simp,by simp,by simp,by simp [hist]⟩
    | succ i ih =>
      obtain ⟨W,row,col,mass,cap⟩ := ih (by omega)
      let T := univ.filter (fun g => t*a ≤ hist op W g)
      have full : (∑x, ∑y,W x y)≤ i*a := by
        simpa [a,mul_comm] using (sum_le_sum (s:=univ) (fun x _=>row x))
      have tc : T.card≤rounds/t := by
        have load : T.card*(t*a)≤∑ g, hist op W g := calc
          _ = ∑ _g∈T,t*a := by simp
          _ ≤ ∑ g∈T,hist op W g := sum_le_sum (fun g hg=>(mem_filter.mp hg).2)
          _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _)
        rw [hist_sum,←Nat.mul_assoc] at load
        exact (Nat.le_div_iff_mul_le ht).mpr
          ((Nat.le_of_mul_le_mul_right (load.trans full) hx).trans (by omega))
      obtain ⟨σ,hσ⟩ := avoid T tc
      let good := univ.filter (fun x => op x (σ x)∉T)
      let V (x y : X) := if x∈good then (if σ x=y then 1 else 0) else 0
      have vr (x : X) : (∑y,V x y)=(if x∈good then 1 else 0) := by
        by_cases h : x∈good <;> simp [V,h]
      have vc (y : X) : (∑x,V x y)≤1 := by
        calc
          _ ≤ ∑x : X,if x=σ.symm y then 1 else 0 := by
            apply sum_le_sum
            intro x _
            by_cases h : x∈good <;> simp [V,h,←Equiv.eq_symm_apply]
          _ = _ := by simp
      have totalV : (∑x,∑y,V x y)=good.card := by simp_rw [vr]; simp
      have gc : a≤good.card+K := by
        have parts := Finset.card_filter_add_card_filter_not
          (s:=univ) (p:=fun x:X=>op x (σ x)∈T)
        change a≤(univ.filter (fun x=>op x (σ x)∉T)).card+K
        simp only [card_univ] at parts
        dsimp [a]
        omega
      have smallV : (∑x,∑y,V x y)≤a := by
        rw [totalV]
        exact card_le_univ good
      have miss (g : G) (hg : g∈T) : hist op V g=0 := by
        unfold hist
        apply sum_eq_zero
        intro x _
        apply sum_eq_zero
        intro y _
        by_cases e : op x y=g
        · by_cases h : x∈good
          · have ne : σ x≠y := fun eq=> (mem_filter.mp h).2 (by simpa [eq,e] using hg)
            simp [e,V,h,ne]
          · simp [e,V,h]
        · simp [e]
      refine ⟨fun x y=>W x y+V x y,?_,?_,?_,?_⟩
      · intro x
        rw [sum_add_distrib,vr]
        split_ifs <;> have := row x <;> omega
      · intro y
        rw [sum_add_distrib]
        have := col y
        have := vc y
        omega
      · simp only [sum_add_distrib,Nat.succ_mul,totalV]
        omega
      · intro g
        rw [hist_add]
        by_cases hg : g∈T
        · simpa [miss g hg] using cap g
        · have prev : hist op W g<t*a := by simpa [T] using hg
          have add := (hist_le_total op V g).trans smallV
          rw [Nat.add_mul,one_mul]
          omega
  exact loop rounds le_rfl

omit [Fintype G] in
theorem hist_mul (op : X→X→G) (L : ℕ) (W : X→X→ℕ) (g : G) :
    hist op (fun x y=>L*W x y) g=L*hist op W g := by
  simp [hist,mul_sum,mul_ite]

omit [Fintype G] in
/-- Complete a subcoupling by the independent product of its two residual
marginals. Multiplying the old matrix by L keeps all entries integral.
A row-injective output operation makes the residual output at each site
at most one full marginal site. -/
theorem complete (op : X→X→G) (inj : ∀x, Function.Injective (op x))
    (W : X→X→ℕ) (n K : ℕ)
    (row : ∀x,(∑y,W x y)≤n) (col : ∀y,(∑x,W x y)≤n)
    (mass : n*Fintype.card X≤(∑x,∑y,W x y)+n*K) :
    ∃ L : ℕ, 0<L ∧ ∃ V : X→X→ℕ,
      (∀ x, (∑y,(L*W x y+V x y))=L*n) ∧
      (∀ y, (∑x,(L*W x y+V x y))=L*n) ∧
      (∑x,∑y,V x y)≤L*n*K ∧ ∀ g, hist op V g ≤ L*n := by
  classical
  let R (x : X) := n-∑y,W x y
  let C (y : X) := n-∑x,W x y
  let M := ∑x,R x
  have re (x : X) : R x+(∑y,W x y)=n := Nat.sub_add_cancel (row x)
  have ce (y : X) : C y+(∑x,W x y)=n := Nat.sub_add_cancel (col y)
  have totalR : M+(∑x,∑y,W x y)=n*Fintype.card X := by
    have s := sum_congr (s₁:=univ) rfl (fun x _=>re x)
    simpa [M,sum_add_distrib,mul_comm] using s
  have totalC : (∑y,C y)+(∑x,∑y,W x y)=n*Fintype.card X := by
    have s := sum_congr (s₁:=univ) rfl (fun y _=>ce y)
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at s
    rw [sum_comm (f:=fun x y=>W x y),Nat.mul_comm n]
    exact s
  have cm : (∑y,C y)=M := by omega
  by_cases hm : M=0
  · have rz (x : X) : R x=0 := by
      have := Finset.single_le_sum (f:=R) (fun _ _=>Nat.zero_le _) (mem_univ x)
      change R x≤M at this
      omega
    have cz (y : X) : C y=0 := by
      have := Finset.single_le_sum (f:=C) (fun _ _=>Nat.zero_le _) (mem_univ y)
      omega
    refine ⟨1,by decide,fun _ _=>0,?_,?_,by simp,by simp [hist]⟩
    · intro x
      simpa [rz x] using re x
    · intro y
      simpa [cz y] using ce y
  · let V (x y : X) := R x*C y
    refine ⟨M,Nat.pos_of_ne_zero hm,V,?_,?_,?_,?_⟩
    · intro x
      simp only [V,sum_add_distrib,←mul_sum,cm]
      rw [Nat.mul_comm (R x),←Nat.mul_add]
      rw [Nat.add_comm _ (R x),re x]
    · intro y
      simp only [V,sum_add_distrib,←mul_sum,←sum_mul]
      change M*(∑x,W x y)+M*C y=M*n
      rw [←Nat.mul_add]
      rw [Nat.add_comm _ (C y),ce y]
    · have budget : M≤n*K := by omega
      simpa [V,←mul_sum,cm,←sum_mul,M,Nat.mul_assoc] using Nat.mul_le_mul_left M budget
    · intro g
      have each (x : X) : (∑y,if op x y=g then V x y else 0)≤R x*n := by
        by_cases existsY : ∃ y, op x y=g
        · obtain ⟨y,hy⟩ := existsY
          have eq (z : X) : op x z=g ↔ z=y := by rw [←hy]; exact (inj x).eq_iff
          simp_rw [eq]
          simp only [sum_ite_eq',mem_univ,ite_true]
          exact Nat.mul_le_mul_left _ (Nat.sub_le n _)
        · push Not at existsY
          simp [existsY]
      have s := sum_le_sum (s:=univ) (fun x _=>each x)
      simpa only [hist,←sum_mul,M] using s

end Erdos142BoundedTransport
