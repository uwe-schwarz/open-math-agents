import Erdos142DirectionSupport
import Erdos142DirectionPrimes

/-! Localization of progression supersaturation by integer scales and
prime divisibility, keeping the entire vertex density in the residue charts. -/
namespace Erdos142SparseSupersaturation
open Finset Real Erdos142General Erdos142DirectionSupport
open scoped Classical

/-- Partition into consecutive blocks of length pH, then into residue classes
modulo p. An edge in a common chart has step divisible by p and less than pH. -/
theorem slices {k N p H I : ℕ} (hk : 2≤k) (pp : 0<p) (hp : 0<H)
    (fit : N≤p*H*I) (B : Finset ℕ) (sub : B⊆range N) :
    B.card≤I*p*r k H+
      ((progressions k N B).filter (fun w=>p∣w.2 ∧ w.2<p*H)).card := by
  classical
  let E := (progressions k N B).filter (fun w=>p∣w.2 ∧ w.2<p*H)
  let D := B \ E.image Prod.fst
  let blocks := range I ×ˢ range p
  let site (c : ℕ × ℕ) (j : ℕ) := p*(H*c.1+j)+c.2
  let row (c : ℕ × ℕ) := (range H).filter (fun j=>site c j∈D)
  have cap (c : ℕ × ℕ) : APFree k (row c) := by
    intro a d hit
    by_contra! positive
    have hs (j : ℕ) (hj : j<k) : site c a + j*(p*d)∈D := by
      have he : site c a + j*(p*d)=site c (a+j*d) := by dsimp [site]; ring
      exact he ▸ (mem_filter.mp (hit j hj)).2
    have h0 := mem_filter.mp (hit 0 (by omega))
    have h1 := mem_filter.mp (hit 1 (by omega))
    simp only [Nat.zero_mul,Nat.add_zero] at h0
    simp only [one_mul] at h1
    have he0 : site c a<N := mem_range.mp (sub (mem_sdiff.mp h0.2).1)
    have he1 : site c a+p*d<N := by
      have hh := hs 1 (by omega)
      rw [one_mul] at hh
      exact mem_range.mp (sub (mem_sdiff.mp hh).1)
    have width : d<H := by have := mem_range.mp h1.1; omega
    have edge : (site c a,p*d)∈progressions k N B := mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr he0,mem_range.mpr (by omega)⟩,
        Nat.mul_pos pp (by omega),fun j hj=>(mem_sdiff.mp (hs j (mem_range.mp hj))).1⟩
    have close : (site c a,p*d)∈E := mem_filter.mpr
      ⟨edge,dvd_mul_right ..,Nat.mul_lt_mul_of_pos_left width pp⟩
    exact (mem_sdiff.mp h0.2).2 (mem_image.mpr ⟨_,close,rfl⟩)
  have bound (c : ℕ × ℕ) : (row c).card≤r k H := le_r (filter_subset ..) (cap c)
  have cover : D⊆blocks.biUnion (fun c=>(row c).image (site c)) := by
    intro a ha
    let u := a/p
    let j := u%H
    let c := (u/H,a%p)
    have hu := Nat.div_add_mod a p
    have hj := Nat.div_add_mod u H
    have eqn : site c j=a := by
      change p*(H*(u/H)+u%H)+a%p=a
      rw [hj]; exact hu
    have lt : a<N := mem_range.mp (sub (mem_sdiff.mp ha).1)
    have big : u<H*I := (Nat.div_lt_iff_lt_mul pp).mpr (by nlinarith only [lt,fit])
    have ci : u/H<I := (Nat.div_lt_iff_lt_mul hp).mpr (by nlinarith only [big])
    exact mem_biUnion.mpr ⟨c,mem_product.mpr ⟨mem_range.mpr ci,mem_range.mpr (Nat.mod_lt _ pp)⟩,
      mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),eqn ▸ ha⟩,eqn⟩⟩
  have dcard : D.card≤I*p*r k H := calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑c∈blocks,((row c).image (site c)).card := card_biUnion_le
    _ ≤ ∑_c∈blocks,r k H := sum_le_sum (fun c _=>card_image_le.trans (bound c))
    _ = _ := by simp [blocks]
  have cost := card_le_card_sdiff_add_card (s:=B) (t:=E.image Prod.fst)
  have ec := card_image_le (s:=E) (f:=Prod.fst)
  change B.card≤D.card+(E.image Prod.fst).card at cost
  change B.card≤I*p*r k H+E.card
  omega

/-- Prime-divisible progressions alone account for the excess over the
total capacity of the p residue classes. -/
theorem modulus {k N p : ℕ} (hk : 2≤k) (pp : 0<p) (B : Finset ℕ) (sub : B⊆range N) :
    B.card≤p*r k (N/p+1)+((progressions k N B).filter (fun w=>p∣w.2)).card := by
  have h := Nat.div_add_mod N p
  have e := Nat.mod_lt N pp
  have fit : N≤p*(N/p+1)*1 := by nlinarith
  have m := slices hk pp (Nat.succ_pos _) fit B sub
  simp only [one_mul] at m
  exact m.trans (Nat.add_le_add_left (card_le_card (fun _ hx=>mem_filter.mpr
      ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩)) _)

private theorem log_divisors {d Q : ℕ} (hd : 0<d) :
    (∑p∈(Nat.primesLE Q).filter (fun p=>p∣d),log (p:ℝ))≤log (d:ℝ) := by
  classical
  let S := (Nat.primesLE Q).filter (fun p=>p∣d)
  have prime (p) (hp : p∈S) : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have div : (∏p∈S,p)∣d := Finset.prod_primes_dvd d (fun p hp=>(prime p hp).prime) (fun p hp=>(mem_filter.mp hp).2)
  have pos : 0<∏p∈S,p := prod_pos (fun p hp=>(prime p hp).pos)
  have w := log_le_log (show 0<((∏p∈S,p:ℕ):ℝ) by exact_mod_cast pos)
    (show ((∏p∈S,p:ℕ):ℝ)≤d by exact_mod_cast Nat.le_of_dvd hd div)
  push_cast at w
  rw [log_prod (fun p hp=>Nat.cast_ne_zero.mpr (prime p hp).ne_zero)] at w
  exact w

/-- A prime p≤Q has at most 4E log(N+1)/Q surviving common differences,
counted with their progression multiplicities, where E is the total number. -/
theorem prime_sample {k N Q : ℕ} (hk : 2≤k) (hq : 100^4≤Q)
    (B : Finset ℕ) (sub : B⊆range N) :
    ∃p : ℕ, p.Prime ∧ p≤Q ∧ (Q:ℝ)*B.card ≤
      Q*(p*r k (N/p+1):ℕ)+4*log ((N:ℝ)+1)*(progressions k N B).card := by
  classical
  let E := progressions k N B
  let P := Nat.primesLE Q
  let count (p : ℕ) := (E.filter (fun w=>p∣w.2)).card
  have pos : P.Nonempty := ⟨2,Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩⟩
  obtain ⟨p,hp,low⟩ := P.exists_min_image count pos
  obtain ⟨ple,prime⟩ := Nat.mem_primesLE.mp hp
  have incidence (w : ℕ × ℕ) (hw : w∈E) :
      (∑i∈P,if i∣w.2 then log (i:ℝ) else 0)≤log ((N:ℝ)+1) := by
    have m := mem_filter.mp hw
    have lt := mem_range.mp (mem_product.mp m.1).2
    rw [←sum_filter]
    exact (log_divisors m.2.1).trans (log_le_log (by exact_mod_cast m.2.1)
      (by exact_mod_cast (show w.2≤N+1 by omega)))
  have row (i : ℕ) : log (i:ℝ)*count i=∑w∈E,if i∣w.2 then log (i:ℝ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_comm .. 
  have cost : (∑i∈P,log (i:ℝ)*count i)≤E.card*log ((N:ℝ)+1) := by
    simp only [row]
    rw [sum_comm]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum incidence
  have weighted : (∑i∈P,log (i:ℝ))*(count p:ℝ)≤E.card*log ((N:ℝ)+1) := by
    rw [sum_mul]
    exact (sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (by exact_mod_cast low i hi)
      (log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hi).2.one_le)))).trans cost
  have θ := Erdos142DirectionPrimes.theta_quarter hq
  rw [Chebyshev.theta_eq_sum_primesLE_log] at θ
  have est := (mul_le_mul_of_nonneg_right θ (Nat.cast_nonneg (count p))).trans weighted
  have base : B.card≤p*r k (N/p+1)+count p := modulus hk prime.pos B sub
  have last := mul_le_mul_of_nonneg_left (show (B.card:ℝ)≤(p*r k (N/p+1):ℕ)+count p by exact_mod_cast base)
    (Nat.cast_nonneg (α:=ℝ) Q)
  refine ⟨p,prime,ple,?_⟩
  change _≤_+4*log ((N:ℝ)+1)*E.card
  nlinarith only [last,est]

/-- One edge budget controls the entire collection of scale deficits,
including prime powers. The chosen internal and external chart sizes can
vary independently with the modulus. -/
theorem all_moduli {k N : ℕ} (hk : 2≤k) (B : Finset ℕ) (sub : B⊆range N)
    (M : Finset ℕ) (H I : ℕ→ℕ) (hp : ∀p∈M, 0<p) (hH : ∀p∈M,0<H p)
    (fit : ∀p∈M, N≤p*H p*I p) :
    ∑p∈M, ArithmeticFunction.vonMangoldt p*((B.card-I p*p*r k (H p):ℕ):ℝ) ≤
      ∑w∈progressions k N B, log (w.2:ℝ) := by
  classical
  let E := progressions k N B
  let good (p : ℕ) (w : ℕ×ℕ) := p∣w.2 ∧ w.2<p*H p
  let T (p : ℕ) := E.filter (good p)
  let Λ := ArithmeticFunction.vonMangoldt
  have siteBound (p) (pM : p∈M) : B.card-I p*p*r k (H p)≤(T p).card := by
    have h := slices hk (hp p pM) (hH p pM) (fit p pM) B sub
    exact Nat.sub_le_of_le_add (by simpa only [Nat.add_comm] using h)
  have row (p) : Λ p*(T p).card=∑w∈E, if good p w then Λ p else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_comm .. 
  have col (w : ℕ×ℕ) (hw : w∈E) : (∑p∈M, if good p w then Λ p else 0)≤log (w.2:ℝ) := by
    rw [←sum_filter,←ArithmeticFunction.vonMangoldt_sum]
    have pos := (mem_filter.mp hw).2.1
    apply sum_le_sum_of_subset_of_nonneg (t:=w.2.divisors)
    · intro p h
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2.1,pos.ne'⟩
    · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  calc _ ≤ ∑p∈M, Λ p*(T p).card := sum_le_sum (fun p h => mul_le_mul_of_nonneg_left
          (by exact_mod_cast siteBound p h) ArithmeticFunction.vonMangoldt_nonneg)
       _ = ∑w∈E, ∑p∈M, if good p w then Λ p else 0 := by simp only [row]; rw [sum_comm]
       _ ≤ _ := sum_le_sum col

end Erdos142SparseSupersaturation
