import Erdos142OrbitCover
import Mathlib.NumberTheory.LSeries.WeakPNT

/-! A finite choice of prime and symmetry order at every interval length.
The symmetry order can grow while the multiplicative cost stays below any
prescribed budget tending to infinity. -/
noncomputable section
namespace Erdos142OrbitWindows
open Filter Finset Real Erdos142General Erdos142General.Folds
open scoped Topology Classical

private def primes (h N : ℕ) := (Ioc 0 N).filter (fun p => p.Prime ∧ p ≡ 1 [MOD h])

/-- Every sufficiently large doubled interval contains a prime congruent
to one modulo any prescribed fixed positive integer. -/
theorem prime_window {h : ℕ} (hp : 0<h) :
    ∀ᶠ N : ℕ in atTop, ∃p, p.Prime ∧ N<p ∧ p≤2*N ∧ h∣p-1 := by
  letI : NeZero h := ⟨hp.ne'⟩
  let θ (N : ℕ) := ∑p∈primes h N,log p
  let c := (h.totient:ℝ)⁻¹
  have cp : 0<c := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr hp)
  have T : Tendsto (fun N : ℕ => θ N/(N:ℝ)) atTop (𝓝 c) := by
    have b := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (by simp : Nat.Coprime 1 h)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa [θ,primes,c,Function.comp_def] using b
  have twice : Tendsto (fun N : ℕ => 2*N) atTop atTop :=
    tendsto_atTop_mono (fun N => by omega : ∀N : ℕ, N≤2*N) tendsto_id
  have du := T.eventually_lt_const (show c<3*c/2 by linarith)
  have dl := (T.comp twice).eventually_const_lt (show 3*c/4<c by linarith)
  filter_upwards [du,dl,eventually_gt_atTop 0] with N upper lower np
  have nr : (0:ℝ)<N := by exact_mod_cast np
  change 3*c/4<θ (2*N)/(2*N:ℕ) at lower
  push_cast at lower
  have U := (div_lt_iff₀ nr).mp upper
  have D := (lt_div_iff₀ (by positivity)).mp lower
  have inc : θ N<θ (2*N) := by linarith
  have no : ¬primes h (2*N)⊆primes h N := by
    intro sub
    have rev : primes h N⊆primes h (2*N) := by
      intro a ha
      obtain ⟨x,y⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp x).1,by have := (mem_Ioc.mp x).2; omega⟩,y⟩
    have eq := Subset.antisymm sub rev
    exact inc.ne (by dsimp [θ]; rw [eq])
  obtain ⟨p,hi,lo⟩ := not_subset.mp no
  obtain ⟨range,pr,con⟩ := mem_filter.mp hi
  have bound := mem_Ioc.mp range
  have gt : N<p := by
    by_contra! small
    exact lo (mem_filter.mpr ⟨mem_Ioc.mpr ⟨bound.1,small⟩,pr,con⟩)
  exact ⟨p,pr,gt,bound.2,(Nat.modEq_iff_dvd' pr.pos).mp con.symm⟩

def order (j : ℕ) := (2^j)^3
def cost (j : ℕ) := (16*(order j)^3)^(15*(2^j)^2)

def Admit (j N b : ℕ) : Prop := cost j ≤ b ∧ ∃p∈Ioc (2*N) (4*N),
  p.Prime ∧ order j∣p-1 ∧ (Erdos142UnityTags.obstruction (order j)).natAbs<p ∧ 16*(order j)^3≤p

def stage (N b : ℕ) := Nat.findGreatest (fun j => Admit j N b) N

theorem admit_fixed (j : ℕ) {b : ℕ→ℕ} (grow : Tendsto b atTop atTop) :
    ∀ᶠ N : ℕ in atTop, Admit j N (b N) := by
  have hpos : 0<order j := by unfold order; positivity
  have twice : Tendsto (fun N : ℕ => 2*N) atTop atTop :=
    tendsto_atTop_mono (fun N => by omega : ∀N : ℕ, N≤2*N) tendsto_id
  filter_upwards [grow.eventually_ge_atTop (cost j),twice.eventually (prime_window hpos),
    eventually_ge_atTop (Erdos142UnityTags.obstruction (order j)).natAbs,
    eventually_ge_atTop (16*(order j)^3)] with N fee got det big
  obtain ⟨p,hp,lo,hi,dv⟩ := got
  exact ⟨fee,p,mem_Ioc.mpr ⟨lo,by omega⟩,hp,dv,by omega,by omega⟩

theorem stage_top {b : ℕ→ℕ} (grow : Tendsto b atTop atTop) :
    Tendsto (fun N => stage N (b N)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [eventually_ge_atTop j,admit_fixed j grow] with N le ok
  exact Nat.le_findGreatest le ok

theorem adaptive {k : ℕ} (hk : 3≤k) {b : ℕ→ℕ} (grow : Tendsto b atTop atTop) :
    ∀ᶠ N : ℕ in atTop, let h := order (stage N (b N))
    ∃p∈Ioc (2*N) (4*N), p.Prime ∧ ∃g : ZMod p, IsPrimitiveRoot g h ∧
      ∃A : Finset (ZMod p), Free k A ∧ A.image (g*·)=A ∧
        h*r k N≤b N*A.card ∧ A.card≤4*r k N := by
  filter_upwards [admit_fixed 0 grow] with N base
  let j := stage N (b N)
  let h := order j
  have hj : Admit j N (b N) := Nat.findGreatest_spec (P:=fun u => Admit u N (b N)) (Nat.zero_le _) base
  obtain ⟨fee,p,pN,pr,dv,det,big⟩ := hj
  letI : Fact p.Prime := ⟨pr⟩
  have hp : 0<h := by dsimp [h,order]; positivity
  letI : NeZero (p-1) := ⟨by have := pr.two_le; omega⟩
  letI : HasEnoughRootsOfUnity (ZMod p) h := HasEnoughRootsOfUnity.of_dvd _ dv
  obtain ⟨g,pg⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (ZMod p) h
  obtain ⟨A,free,stable,size⟩ := Erdos142OrbitCover.invariant hk hp (by positivity : 0<2^j) le_rfl g pg det big
  have r₁ : r k N≤r k (p/2) := r_mono k (by have := (mem_Ioc.mp pN).1; omega)
  have lower := (Nat.mul_le_mul_left h r₁).trans (size.trans (Nat.mul_le_mul_right _ fee))
  have fr := free.fold_free (by omega : 2≤k) (by simp : Nat.Coprime 1 p) 0
  have fv (x : ZMod p) : fold 1 0 x=x.val := by simp [Folds.fold]
  have cA : (A.image (fold 1 0)).card=A.card := by
    rw [show fold (q:=p) 1 0=ZMod.val by funext x; exact fv x]
    exact card_image_of_injective A (ZMod.val_injective _)
  have bound := le_r (N:=p) (S:=A.image (fold 1 0)) (fun x hx => by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (by rw [fv]; exact ZMod.val_lt y)) fr
  rw [cA] at bound
  have four (n : ℕ) : r k (2*n)≤2*r k n := by simpa [two_mul] using r_add_le k n n (by omega)
  have top := bound.trans ((r_mono k (mem_Ioc.mp pN).2).trans (show r k (4*N)≤4*r k N by
    have x := four (2*N)
    rw [show 2*(2*N)=4*N by ring] at x
    have y := four N
    omega))
  exact ⟨p,pN,pr,g,pg,A,free,stable,lower,top⟩

end Erdos142OrbitWindows
