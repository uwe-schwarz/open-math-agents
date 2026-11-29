import Erdos142SumsetModel
import Erdos142PeriodicDensity

/-! Couplings of the uniform law on a progression-free set whose sum
avoids concentration. Both endpoints have exactly the source marginal. -/
noncomputable section
namespace Erdos142SumCoupling
open Finset Erdos142General
open scoped Pointwise Classical

/-- Match a cheapest available pair, allowing a point to match itself.
Every edge is at least as costly as one of the matches at its endpoints. -/
theorem greedy (f : ℕ → ℝ) (A : Finset ℕ) :
    ∃ σ : ℕ → ℕ, (∀ x∈A, σ x∈A ∧ σ (σ x)=x) ∧
    ∀ x∈A, ∀ y∈A, min (f (x+σ x)) (f (y+σ y)) ≤ f (x+y) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A.Nonempty
    · obtain ⟨⟨a,b⟩,ab,low⟩ := exists_min_image (A ×ˢ A)
        (fun q : ℕ × ℕ => f (q.1+q.2)) (h.product h)
      obtain ⟨ha,hb⟩ := mem_product.mp ab
      let B := (A.erase a).erase b
      have sub : B ⊂ A := (erase_subset b _).trans_ssubset (erase_ssubset ha)
      obtain ⟨τ,hτ,stable⟩ := ih B sub
      let σ (x : ℕ) := if x=a then b else if x=b then a else τ x
      have sa : σ a = b := by simp [σ]
      have sb : σ b = a := by by_cases eq : b=a <;> simp_all [σ]
      have inside (x) (hx : x∈A) (na : x≠a) (nb : x≠b) : x∈B := by simp [B,na,nb,hx]
      have rest (x) (hx : x∈B) : σ x=τ x := by
        obtain ⟨nb,hs⟩ := mem_erase.mp hx
        simp [σ,nb,(mem_erase.mp hs).1]
      have cheap (x y : ℕ) (hx : x∈A) (hy : y∈A) : f (a+b)≤f (x+y) :=
        low (x,y) (mem_product.mpr ⟨hx,hy⟩)
      refine ⟨σ,?_,?_⟩
      · intro x hx
        by_cases ea : x=a
        · subst x; simp [sa,sb,hb]
        by_cases eb : x=b
        · subst x; simp [sb,sa,ha]
        have hxB := inside x hx ea eb
        have ⟨ht,he⟩ := hτ x hxB
        rw [rest x hxB,rest _ ht]
        exact ⟨sub.subset ht,he⟩
      · intro x hx y hy
        by_cases ea : x=a
        · subst x; rw [sa]; exact (min_le_left ..).trans (cheap _ _ hx hy)
        by_cases eb : x=b
        · subst x; rw [sb,add_comm b a]; exact (min_le_left ..).trans (cheap _ _ hx hy)
        by_cases fa : y=a
        · subst y; rw [sa]; exact (min_le_right ..).trans (cheap _ _ hx hy)
        by_cases fb : y=b
        · subst y; rw [sb,add_comm b a]; exact (min_le_right ..).trans (cheap _ _ hx hy)
        have xx := inside x hx ea eb
        have yy := inside y hy fa fb
        rw [rest x xx,rest y yy]
        exact stable x xx y yy
    · simp only [not_nonempty_iff_eq_empty] at h
      subst A
      exact ⟨id,by simp,by simp⟩

/-- One involution works at all levels of the same cost. Its high-cost
endpoints have their entire sumset inside the corresponding upper level. -/
theorem levels {k : ℕ} (hk : 3≤k) (A : Finset ℕ) (cap : APFree k A) (f : ℕ → ℝ) :
    ∃ σ : ℕ → ℕ, (∀ x∈A, σ x∈A ∧ σ (σ x)=x) ∧
      ∀ t : ℝ, (A.filter (fun x => t≤f (x+σ x))).card ≤
        2*r k (32*((A+A).filter (fun s => t≤f s)).card) := by
  obtain ⟨σ,bij,low⟩ := greedy f A
  refine ⟨σ,bij,fun t => ?_⟩
  let B := A.filter (fun x => t≤f (x+σ x))
  have sub : B+B ⊆ (A+A).filter (fun s => t≤f s) := by
    intro s hs
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hs
    obtain ⟨xa,xc⟩ := mem_filter.mp hx
    obtain ⟨ya,yc⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨add_mem_add xa ya,(le_min xc yc).trans (low _ xa _ ya)⟩
  have free : APFree k B := fun a d hit => cap a d (fun j hj => (mem_filter.mp (hit j hj)).1)
  exact (Erdos142SumsetModel.sumset_bound hk B free).trans (Nat.mul_le_mul_left 2
    (r_mono k (Nat.mul_le_mul_left 32 (card_le_card sub))))

private theorem ternary {k : ℕ} (hk : 3≤k) (j M : ℕ) : 2^j*r k M ≤ r k (3^j*M) := by
  induction j with
  | zero => simp
  | succ j ih => simpa only [pow_succ',Nat.mul_assoc] using
      (Nat.mul_le_mul_left 2 ih).trans (r_ternary k hk (3^j*M))

/-- The cheapest-pair rule controls a general cost by its counting
second moment over the sumset, uniformly over interval lengths. -/
theorem cost {k N : ℕ} (hk : 3≤k) (A : Finset ℕ) (cap : APFree k A)
    (f : ℕ → ℝ) (pos : ∀ s ∈ A+A, 0≤f s) {τ : ℝ} (ht : 0<τ)
    (budget : 32 * (∑ s∈A+A, (f s)^2) ≤ (N:ℝ)*τ^2) :
    ∃ σ : ℕ → ℕ, (∀ x∈A, σ x∈A ∧ σ (σ x)=x) ∧
      ∑ x∈A, f (x+σ x) ≤ τ*(A.card+28*r k N) := by
  obtain ⟨σ,hσ,level⟩ := levels hk A cap f
  refine ⟨σ,hσ,?_⟩
  let F (x : ℕ) := f (x+σ x)
  let q : ℝ := 7/4
  let T (j : ℕ) := τ*q^j
  let B (j : ℕ) := A.filter (fun x => T j≤F x)
  let U (j : ℕ) := (A+A).filter (fun s => T j≤f s)
  have qp : 0<q := by norm_num [q]
  have scale (j : ℕ) : 3^j*(32*(U j).card)≤N := by
    have lo : ((U j).card:ℝ)*(T j)^2 ≤ ∑ s∈A+A, (f s)^2 := calc
      _ = ∑ _s∈U j, (T j)^2 := by simp
      _ ≤ ∑ s∈U j,(f s)^2 := sum_le_sum (fun s hs =>
        pow_le_pow_left₀ (mul_nonneg ht.le (pow_nonneg qp.le j)) (mem_filter.mp hs).2 _)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
    have pw : (3:ℝ)^j ≤ (q^j)^2 := by
      rw [←pow_mul,Nat.mul_comm,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num [q]) _
    have a := mul_le_mul_of_nonneg_left pw (show 0≤((U j).card:ℝ)*τ^2 by positivity)
    dsimp only [T] at lo
    rw [mul_pow] at lo
    have fin : (3:ℝ)^j*(32*(U j).card) ≤ N := by
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos ht)).mp
      nlinarith only [a,lo,budget]
    exact_mod_cast fin
  have count (j : ℕ) : (2:ℝ)^j*(B j).card ≤ 2*r k N := by
    have le : (B j).card≤2*r k (32*(U j).card) := level (T j)
    have tr := (ternary hk j (32*(U j).card)).trans (r_mono k (scale j))
    exact_mod_cast (show 2^j*(B j).card ≤ 2*r k N by
      have m := Nat.mul_le_mul_left (2^j) le; nlinarith only [m,tr])
  let sumTo (j : ℕ) := ∑ x∈A, min (F x) (T j)
  let c := τ*(2*q)*r k N
  have step (j : ℕ) : sumTo (j+1) ≤ sumTo j + c*(7/8:ℝ)^j := by
    have row (x : ℕ) : min (F x) (T (j+1)) ≤ min (F x) (T j) +
        (if T j≤F x then T (j+1) else 0) := by
      by_cases h : T j≤F x
      · simp only [h,ite_true,min_eq_right h]
        exact (min_le_right ..).trans (le_add_of_nonneg_left (mul_nonneg ht.le (pow_nonneg qp.le j)))
      · simp only [h,ite_false,add_zero,min_eq_left (le_of_not_ge h),min_le_left]
    have b := sum_le_sum (s:=A) (fun x _ => row x)
    rw [sum_add_distrib,sum_ite, sum_const, sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_zero,add_zero] at b
    apply b.trans
    apply add_le_add_right
    change ((B j).card:ℝ)*T (j+1) ≤ _
    have fac : (q/2)^j * (2:ℝ)^j = q^j := by rw [←mul_pow]; norm_num
    have h := mul_le_mul_of_nonneg_left (count j)
      (show 0 ≤ τ*q*(q/2)^j by positivity)
    have eq : (q/2) = (7/8:ℝ) := by norm_num [q]
    rw [←eq]
    dsimp only [T,c]
    rw [pow_succ]
    nlinarith only [h,congrArg (fun z : ℝ => τ*q*((B j).card:ℝ)*z) fac]
  have sums (J : ℕ) : sumTo J ≤ τ*A.card + c*∑ j∈range J,(7/8:ℝ)^j := by
    induction J with
    | zero =>
      have h := sum_le_sum (s:=A) (fun x _ => min_le_right (F x) (T 0))
      simpa [sumTo,T,mul_comm] using h
    | succ J ih =>
      have h := (step J).trans (add_le_add_left ih _)
      simpa only [sum_range_succ,mul_add,add_assoc] using h
  obtain ⟨J,hj⟩ := pow_unbounded_of_one_lt ((∑ s∈A+A, f s)/τ) (show 1<q by norm_num [q])
  have endpt (x : ℕ) (hx : x∈A) : F x ≤ T J :=
    (single_le_sum pos (add_mem_add hx (hσ x hx).1)).trans (by
      dsimp [T]; linarith only [(div_lt_iff₀ ht).mp hj])
  have eq : sumTo J=∑ x∈A, f (x+σ x) := sum_congr rfl (fun x hx => min_eq_left (endpt x hx))
  have g := geom_sum_mul (7/8:ℝ) J
  have geo : (∑ j∈range J, (7/8:ℝ)^j) ≤ 8 := by nlinarith only [g, pow_nonneg (by norm_num : 0≤(7/8:ℝ)) J]
  have h := (sums J).trans (add_le_add_right (mul_le_mul_of_nonneg_left geo
    (show 0≤c by dsimp [c]; positivity)) _)
  rw [eq] at h
  dsimp [c,q] at h
  linarith only [h]

def row (A : Finset ℕ) (σ : ℕ → ℕ) (s : ℕ) : ℝ :=
  (A.filter (fun x => x+σ x=s)).card

def load (A : Finset ℕ) : List (ℕ → ℕ) → ℕ → ℝ
  | [], _ => 0
  | σ :: L, s => row A σ s + load A L s

private theorem load_nonnegative (A : Finset ℕ) (L : List (ℕ → ℕ)) (s : ℕ) :
    0≤load A L s := by
  induction L with
  | nil => exact le_rfl
  | cons σ L ih => exact add_nonneg (Nat.cast_nonneg _) ih

theorem cross (A : Finset ℕ) (σ : ℕ → ℕ) (map : ∀ x∈A, σ x∈A)
    (f : ℕ → ℝ) :
    ∑ s∈A+A, row A σ s*f s = ∑ x∈A,f (x+σ x) := by
  have h := sum_fiberwise_of_maps_to (s:=A) (t:=A+A) (g:=fun x=>x+σ x)
    (fun x hx=>add_mem_add hx (map x hx)) (fun x=>f (x+σ x))
  rw [←h]
  apply sum_congr rfl
  intro s _
  rw [show row A σ s*f s = ∑ _x∈A.filter (fun x=>x+σ x=s),f s by simp [row]]
  exact sum_congr rfl (fun x hx => congrArg f (mem_filter.mp hx).2.symm)

private theorem row_sq (A : Finset ℕ) (σ : ℕ → ℕ) (map : ∀ x∈A, σ x∈A) :
    ∑ s∈A+A, (row A σ s)^2 ≤ (A.card:ℝ)^2 := by
  have h := cross A σ map (fun _ => (1:ℝ))
  simp only [mul_one,sum_const,nsmul_eq_mul] at h
  rw [←h]
  exact sum_sq_le_sq_sum_of_nonneg (fun s _ => Nat.cast_nonneg _)

/-- A finite mixture of involutions. Choose a point of A uniformly and a
list entry uniformly, and pair the point with its image under that entry.
Both endpoint laws are uniform, and this bounds the collision count of
the sum without assuming independence of those endpoints. -/
theorem diffuse_of_card_le {k N : ℕ} (hk : 3≤k) (hN : 0<N) (A : Finset ℕ)
    (size_bound : A.card≤r k N) (cap : APFree k A) :
    ∃ L : List (ℕ → ℕ), L.length=N ∧
      (∀ σ∈L, ∀ x∈A, σ x∈A ∧ σ (σ x)=x) ∧
      (∑ s∈A+A, (load A L s)^2) ≤ 131072*(N:ℝ)*(r k N:ℝ)^2 := by
  let R := (r k N:ℝ)
  have nr : (0:ℝ)<N := by exact_mod_cast hN
  have rp : 0<R := by dsimp [R]; exact_mod_cast Erdos142General.Periodic.r_pos (show 2≤k by omega) hN
  have ar : (A.card:ℝ)≤R := by dsimp [R]; exact_mod_cast size_bound
  have iterate (m : ℕ) : ∃ L : List (ℕ → ℕ), L.length=m ∧
      (∀ σ∈L, ∀ x∈A, σ x∈A ∧ σ (σ x)=x) ∧
      (N:ℝ)*(∑ s∈A+A, (load A L s)^2) ≤ 32768*R^2*((N:ℝ)+m)^2 := by
    induction m with
    | zero =>
      exact ⟨[],rfl,by simp,by simp only [load,zero_pow (by decide : 2≠0),sum_const_zero,mul_zero]; positivity⟩
    | succ m ih =>
      obtain ⟨L,hl,hm,he⟩ := ih
      let z := (N:ℝ)+m
      let τ := 1024*R*z/N
      have zp : 0<z := by dsimp [z]; positivity
      have tp : 0<τ := by dsimp [τ]; positivity
      have budget : 32*(∑ s∈A+A, (load A L s)^2) ≤ (N:ℝ)*τ^2 := by
        dsimp only [τ]
        rw [div_pow]
        rw [mul_div_assoc',le_div_iff₀ (sq_pos_of_pos nr)]
        change (N:ℝ)*_ ≤ 32768*R^2*z^2 at he
        nlinarith only [mul_le_mul_of_nonneg_left he (show 0≤32*(N:ℝ) by positivity)]
      obtain ⟨σ,hσ,small⟩ := cost hk A cap (load A L) (fun s _ => load_nonnegative A L s) tp budget
      have map (x) (hx : x∈A) := (hσ x hx).1
      have e : (∑ s∈A+A, (load A (σ::L) s)^2) =
          (∑ s∈A+A, (load A L s)^2) + 2*(∑ x∈A,load A L (x+σ x)) +
            ∑ s∈A+A,(row A σ s)^2 := by
        have add (s : ℕ) : (load A (σ::L) s)^2 = (load A L s)^2 +
            2*(row A σ s * load A L s)+(row A σ s)^2 := by simp only [load]; ring
        simp only [add,sum_add_distrib,←mul_sum,cross A σ map (load A L)]

      have cap_cost := small.trans (mul_le_mul_of_nonneg_left
        (show (A.card:ℝ)+28*r k N≤29*R by change (A.card:ℝ)+28*R≤_; linarith only [ar]) tp.le)
      have norm_cost := mul_le_mul_of_nonneg_left cap_cost nr.le
      have teq : (N:ℝ)*τ=1024*R*z := by dsimp [τ]; field_simp
      have row_cost := (row_sq A σ map).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ar 2)
      have extra := mul_le_mul_of_nonneg_left row_cost nr.le
      have nz : (N:ℝ)≤z := le_add_of_nonneg_right (Nat.cast_nonneg m)
      have slack := mul_le_mul_of_nonneg_right nz (sq_nonneg R)
      refine ⟨σ::L,by simp [hl],?_,?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl|old
        · exact hσ
        · exact hm _ old
      · rw [e]
        change (N:ℝ)*_ ≤ 32768*R^2*z^2 at he
        rw [Nat.cast_succ,←add_assoc]
        change (N:ℝ)*_ ≤ 32768*R^2*(z+1)^2
        nlinarith only [he,extra,norm_cost,slack,congrArg (fun v : ℝ => 29*R*v) teq,
          mul_nonneg (sq_nonneg R) zp.le,sq_nonneg R]
  obtain ⟨L,size,maps,le⟩ := iterate N
  refine ⟨L,size,maps,(mul_le_mul_iff_right₀ nr).mp ?_⟩
  change (N:ℝ)*_ ≤ (N:ℝ)*(131072*N*R^2)
  nlinarith only [le]

/-- Uniform endpoint marginals for a specified ambient interval. -/
theorem diffuse {k N : ℕ} (hk : 3≤k) (hN : 0<N) (A : Finset ℕ) (fit : A⊆range N)
    (cap : APFree k A) :
    ∃ L : List (ℕ → ℕ), L.length=N ∧
      (∀ σ∈L, ∀ x∈A, σ x∈A ∧ σ (σ x)=x) ∧
      (∑ s∈A+A, (load A L s)^2) ≤ 131072*(N:ℝ)*(r k N:ℝ)^2 :=
  diffuse_of_card_le hk hN A (le_r fit cap) cap

end Erdos142SumCoupling
