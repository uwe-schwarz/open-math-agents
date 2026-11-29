import Erdos142FoldTransfer
import Erdos142Sifting
import Erdos142GeneralUpper

/-! A fixed power saving for large self-overlaps of a cyclic progression-free
set. A product of popular shifts has a large fiber along the direction
(0,1,...,L-1). Pairing two elements of this fiber tests all L multiples of
one difference against the original set. -/
noncomputable section
namespace Erdos142PopularPeriods
open Finset Erdos142General Erdos142General.Folds Erdos142Sifting
open scoped Classical Pointwise

variable {p : ℕ} [Fact p.Prime]
abbrev F (p : ℕ) := ZMod p

def popular (A : Finset (F p)) (η : ℝ) : Finset (F p) :=
  univ.filter (fun h => η*A.card≤(diffCount A h:ℝ))

/-- Every progression through a source point has at most r(k,L) other
labelled hits among its first L positions, counting its starting point. -/
theorem along_shift {k L : ℕ} (hk : 2≤k) (hL : L≤p) (A : Finset (F p)) (free : Free k A)
    (b d : F p) (nd : d≠0) :
    (∑ j : Fin L, diffCount A (b+(j.val : F p)*d)) ≤ A.card*r k L := by
  let positions (x : F p) : Finset ℕ := (range L).filter (fun j : ℕ=>x+(b+(j:F p)*d)∈A)
  have cap (x : F p) : APFree k (positions x) := by
    intro a e hits
    have hz := free ((x+b)+(a:F p)*d) ((e:F p)*d) (fun i hi => by
      have h := (mem_filter.mp (hits i hi)).2
      simpa only [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc,add_assoc] using h)
    have ez := (mul_eq_zero.mp hz).resolve_right nd
    have one := mem_range.mp (mem_filter.mp (hits 1 (by omega))).1
    have ep : e<p := by omega
    have eq := congrArg ZMod.val ez
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt ep] using eq
  have each (x : F p) : (positions x).card≤r k L := le_r (filter_subset ..) (cap x)
  calc
    _ = ∑j∈range L, ∑x∈A,if x+(b+(j:F p)*d)∈A then 1 else 0 := by
      rw [←Fin.sum_univ_eq_sum_range]
      simp [diffCount]
    _ = ∑x∈A,(positions x).card := by rw [sum_comm]; simp [positions]
    _ ≤ ∑_x∈A,r k L := sum_le_sum (fun x _=>each x)
    _ = _ := by simp

theorem along {k L : ℕ} (hk : 2≤k) (hL : L≤p) (A : Finset (F p)) (free : Free k A)
    (d : F p) (nd : d≠0) :
    (∑j : Fin L,diffCount A ((j.val:F p)*d))≤A.card*r k L := by
  simpa using along_shift hk hL A free 0 d nd

private theorem correlation (A T : Finset (F p)) (an : A.Nonempty) (s : F p→F p)
    {η : ℝ} (ep : 0≤η) (dense : ∀t∈T,η*A.card≤(diffCount A (s t):ℝ)) :
    (η*T.card)^2*A.card ≤ ∑t∈T,∑u∈T,(diffCount A (s t-s u):ℝ) := by
  let atom (x t : F p) : ℝ := if x+s t∈A then 1 else 0
  have row (t : F p) : ∑x∈A,atom x t=(diffCount A (s t):ℝ) := by simp [atom,diffCount]
  have base := sum_le_sum dense
  have total : η*T.card*A.card≤∑x∈A,∑t∈T,atom x t := by
    rw [sum_comm, sum_congr rfl (fun t _=>row t)]
    simp only [sum_const,nsmul_eq_mul] at base
    linarith only [base]
  have pair (t u : F p) : (∑x∈A,atom x t*atom x u)≤(diffCount A (s t-s u):ℝ) := by
    let K := A.filter (fun x=>x+s t∈A ∧ x+s u∈A)
    have eq : (∑x∈A,atom x t*atom x u)=(K.card:ℝ) := by
      rw [show (K.card:ℝ)=∑x∈A,if x+s t∈A ∧ x+s u∈A then (1:ℝ) else 0 by simp [K]]
      apply sum_congr rfl
      intro x _
      by_cases a : x+s t∈A <;> by_cases b : x+s u∈A <;> simp [atom,a,b]
    rw [eq]
    exact_mod_cast (show K.card≤diffCount A (s t-s u) from
      card_le_card_of_injOn (fun x=>x+s u) (fun x hx=>by
        obtain ⟨_,ht,hu⟩ := mem_filter.mp hx
        apply mem_filter.mpr
        exact ⟨hu,by rwa [show x+s u+(s t-s u)=x+s t by abel]⟩)
        ((add_left_injective (s u)).injOn))
  have moments : (∑x∈A,(∑t∈T,atom x t)^2)≤∑t∈T,∑u∈T,(diffCount A (s t-s u):ℝ) := calc
    _ = ∑x∈A,∑t∈T,∑u∈T,atom x t*atom x u := by
      simp only [pow_two,sum_mul,mul_sum]
      exact sum_congr rfl (fun _ _=>sum_comm)
    _ = ∑t∈T,∑u∈T,∑x∈A,atom x t*atom x u := by rw [sum_comm]; exact sum_congr rfl (fun _ _=>sum_comm)
    _ ≤ _ := sum_le_sum (fun t _=>sum_le_sum (fun u _=>pair t u))
  have estimate := (pow_le_pow_left₀ (by positivity) total 2).trans
    ((sq_sum_le_card_mul_sum_sq (s:=A) (f:=fun x=>∑t∈T,atom x t)).trans
      (mul_le_mul_of_nonneg_left moments (Nat.cast_nonneg _)))
  have pos : 0<(A.card:ℝ) := by exact_mod_cast an.card_pos
  apply le_of_mul_le_mul_left (a:=(A.card:ℝ)) _ pos
  nlinarith only [estimate]

private theorem fiber_bound {k L : ℕ} (hk : 2≤k) (hL : L≤p)
    (A T : Finset (F p)) (an : A.Nonempty) (free : Free k A) (b : Fin L→F p) {η : ℝ}
    (ep : 0≤η) (rich : ∀t∈T,∀j : Fin L,b j+(j.val:F p)*t∈popular A η) :
    ((L:ℝ)*η^2-r k L)*T.card≤L-r k L := by
  obtain ⟨U,us,_,uc⟩ := r_spec (k:=k) (by omega) L
  have rl : (r k L:ℝ)≤L := by
    exact_mod_cast (uc ▸ (card_le_card us).trans_eq (card_range L))
  let n := fun (t u : F p) (j : Fin L)=> (diffCount A ((j.val:F p)*(t-u)):ℝ)
  have lower (j : Fin L) : (η*T.card)^2*A.card≤∑t∈T,∑u∈T,n t u j := by
    have h := correlation A T an (fun t=>b j+(j.val:F p)*t) ep
      (fun t ht => (mem_filter.mp (rich t ht j)).2)
    simpa only [n,mul_sub,add_sub_add_left_eq_sub] using h
  have upper (t u : F p) : ∑j : Fin L,n t u j ≤
      (A.card:ℝ)*(r k L+(if t=u then (L:ℝ)-r k L else 0)) := by
    by_cases eq : t=u
    · subst u
      simp [n,diffCount,mul_comm]
    · have h := along hk hL A free (t-u) (sub_ne_zero.mpr eq)
      simp only [eq,ite_false,add_zero,n]
      exact_mod_cast h
  have sums : (L:ℝ)*(η*T.card)^2*A.card≤
      (A.card:ℝ)*((T.card:ℝ)^2*r k L+T.card*((L:ℝ)-r k L)) := calc
    _ = ∑_ : Fin L,(η*T.card)^2*A.card := by simp; ring
    _ ≤ ∑j : Fin L,∑t∈T,∑u∈T,n t u j := sum_le_sum (fun j _=>lower j)
    _ = ∑t∈T,∑u∈T,∑j : Fin L,n t u j := by rw [sum_comm]; exact sum_congr rfl (fun _ _=>sum_comm)
    _ ≤ ∑t∈T,∑u∈T,(A.card:ℝ)*(r k L+(if t=u then (L:ℝ)-r k L else 0)) :=
      sum_le_sum (fun t _=>sum_le_sum (fun u _=>upper t u))
    _ = _ := by
      simp_rw [mul_add,sum_add_distrib,mul_ite,mul_zero]
      simp only [sum_const,nsmul_eq_mul,sum_ite_eq]
      rw [sum_congr rfl (fun t ht=>ite_eq_left ht),sum_const,nsmul_eq_mul]
      ring
  by_cases ne : T.Nonempty
  · have tp : 0<(T.card:ℝ) := by exact_mod_cast ne.card_pos
    have ap : 0<(A.card:ℝ) := by exact_mod_cast an.card_pos
    apply le_of_mul_le_mul_left (a:=(A.card:ℝ)*T.card) _ (mul_pos ap tp)
    nlinarith only [sums]
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero,mul_zero]; exact sub_nonneg.mpr rl

/-- Popular periods occupy few points in a common fiber for any translation
set U. Each V_j need only contain the differences S−j·U, which gives local
bounds and sumset growth as well as the ambient power saving. -/
theorem expansion {k L : ℕ} (hk : 2≤k) (hL : L≤p) (A : Finset (F p)) (an : A.Nonempty)
    (free : Free k A) {η : ℝ} (ep : 0≤η) (S U : Finset (F p)) (hs : S⊆popular A η)
    (V : Fin L→Finset (F p)) (fit : ∀ j : Fin L,∀x∈S,∀t∈U,x-(j.val:F p)*t∈V j) :
    ((L:ℝ)*η^2-r k L)*(S.card:ℝ)^L*U.card ≤
      ((L:ℝ)-r k L)*∏ j : Fin L,((V j).card:ℝ) := by
  classical
  let W := Fintype.piFinset (fun _ : Fin L=>S)
  let I := W ×ˢ U
  let bins := Fintype.piFinset V
  let f (z : (Fin L→F p)×F p) (j : Fin L) := z.1 j-(j.val : F p)*z.2
  let block (b : Fin L→F p) := I.filter (fun z=>f z=b)
  let T (b : Fin L→F p) := (block b).image Prod.snd
  have maps (z) (hz : z∈I) : f z∈bins := by
    obtain ⟨hw,hu⟩ := mem_product.mp hz
    exact Fintype.mem_piFinset.mpr (fun j=>fit j _ (Fintype.mem_piFinset.mp hw j) _ hu)
  have count : I.card=∑b∈bins,(block b).card := card_eq_sum_card_fiberwise maps
  have bound (b : Fin L→F p) : ((L:ℝ)*η^2-r k L)*(block b).card≤L-r k L := by
    have inj : Set.InjOn Prod.snd (↑(block b) : Set ((Fin L→F p)×F p)) := by
      rintro ⟨v,t⟩ hv ⟨w,s⟩ hw eq
      change t=s at eq
      subst s
      apply congrArg (fun z : Fin L→F p=>(z,t))
      funext j
      have e := congrFun ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) j
      change v j-(j.val:F p)*t=w j-(j.val:F p)*t at e
      exact sub_left_inj.mp e
    rw [←card_image_of_injOn inj]
    apply fiber_bound hk hL A (T b) an free b ep
    intro t ht j
    obtain ⟨⟨v,s⟩,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨member,eq⟩ := mem_filter.mp hz
    have e := congrFun eq j
    change v j-(j.val:F p)*s=b j at e
    change b j+(j.val:F p)*s∈popular A η
    rw [←e,sub_add_cancel]
    exact hs (Fintype.mem_piFinset.mp (mem_product.mp member).1 j)
  have h := sum_le_sum (s:=bins) (fun b _=>bound b)
  rw [←mul_sum,sum_const,nsmul_eq_mul,←Nat.cast_sum,←count] at h
  simp only [I,W,bins,card_product,Fintype.card_piFinset,prod_const,card_univ,
    Fintype.card_fin,Nat.cast_prod,Nat.cast_mul,Nat.cast_pow] at h
  linarith only [h]

/-- Every nonempty subset of the popular periods has a polynomially
large doubling ratio whenever the cap density at L is below η². -/
theorem doubling {k L : ℕ} (hk : 2≤k) (hL : L≤p) (A : Finset (F p)) (an : A.Nonempty)
    (free : Free k A) {η : ℝ} (ep : 0≤η) (S : Finset (F p)) (sn : S.Nonempty)
    (hs : S⊆popular A η) :
    ((L:ℝ)*η^2-r k L)*S.card ≤
      ((L:ℝ)-r k L)*(((S+S).card:ℝ)/S.card)^(∑j : Fin L,(1+j.val)) := by
  let V (j : Fin L) := (1:ℕ) • S-j.val • S
  have h := expansion hk hL A an free ep S S hs V (fun j x hx t ht => by
    apply sub_mem_sub (by simpa using hx)
    simpa only [nsmul_eq_mul] using nsmul_mem_nsmul (n:=j.val) ht)
  let K := ((S+S).card:ℝ)/S.card
  have per (j : Fin L) : ((V j).card:ℝ)≤K^(1+j.val)*S.card := by
    have q := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add sn S 1 j.val
    have h := (NNRat.cast_le (K:=ℝ)).mpr q
    simpa only [NNRat.cast_natCast,NNRat.cast_mul,NNRat.cast_div,NNRat.cast_pow,V,K] using h
  have prodBound : (∏j : Fin L,((V j).card:ℝ))≤K^(∑j : Fin L,(1+j.val))*(S.card:ℝ)^L := calc
    _ ≤ ∏j : Fin L,K^(1+j.val)*S.card := Finset.prod_le_prod₀ (fun _ _=>Nat.cast_nonneg _) (fun j _=>per j)
    _ = _ := by rw [prod_mul_distrib,←Finset.prod_pow_eq_pow_sum]; simp
  obtain ⟨U,us,_,uc⟩ := r_spec (k:=k) (by omega) L
  have rl : (r k L:ℝ)≤L := by exact_mod_cast (uc ▸ (card_le_card us).trans_eq (card_range L))
  have last := h.trans (mul_le_mul_of_nonneg_left prodBound (sub_nonneg.mpr rl))
  have sp : 0<(S.card:ℝ) := by exact_mod_cast sn.card_pos
  apply (mul_le_mul_iff_left₀ (pow_pos sp L)).mp
  change _≤((L:ℝ)-r k L)*K^(∑j : Fin L,(1+j.val))*(S.card:ℝ)^L
  linarith only [last]

/-- If η² > r(k,L)/L, the number of shifts with overlap at least η|A|
is O(p^(1-1/L)), uniformly over all nonempty cyclic k-progression-free sets. -/
theorem power_bound {k L : ℕ} (hk : 2≤k) (lp : 0<L) (hL : L≤p)
    (A : Finset (F p)) (an : A.Nonempty) (free : Free k A) {η : ℝ} (ep : 0≤η) :
    ((L:ℝ)*η^2-r k L)*((popular A η).card:ℝ)^L≤((L:ℝ)-r k L)*(p:ℝ)^(L-1) := by
  have h := expansion hk hL A an free ep (popular A η) univ (fun _ h=>h)
    (fun _=>univ) (fun _ _ _ _ _=>mem_univ _)
  simp only [card_univ,ZMod.card,prod_const,Fintype.card_fin] at h
  have pe : (p:ℝ)^L=(p:ℝ)^(L-1)*p := by
    conv_lhs => rw [show L=L-1+1 by omega]
    rw [pow_succ]
  rw [pe,←mul_assoc] at h
  exact le_of_mul_le_mul_right h (by exact_mod_cast (Fact.out : p.Prime).pos)

/-- Every fixed positive overlap threshold yields a uniform fixed exponent
saving for every sufficiently large prime, for all cyclic caps at once. -/
theorem fixed_saving {k : ℕ} (hk : 3≤k) {η : ℝ} (ep : 0<η) :
    ∃ L : ℕ, 0<L ∧ ∀ (q : ℕ) [Fact q.Prime], L≤q → ∀ A : Finset (F q), A.Nonempty →
      Free k A → η^2*((popular A η).card:ℝ)^L≤2*(q:ℝ)^(L-1) := by
  let L := ack (4*k+1) (k+⌈1/(η^2/2)⌉₊)
  have lp : 0<L := ack_pos .. 
  have den : (r k L:ℝ)<(η^2/2)*L := density_lt_of_ack hk (by positivity) le_rfl
  refine ⟨L,lp,?_⟩
  intro q _ hL A an cap
  have h := power_bound (by omega : 2≤k) lp hL A an cap ep.le
  have ln : (0:ℝ)<L := by exact_mod_cast lp
  have size : 0≤((popular A η).card:ℝ)^L := by positivity
  have coeff := mul_le_mul_of_nonneg_right den.le size
  have rest := mul_nonneg (Nat.cast_nonneg (r k L) : (0:ℝ)≤r k L) (show 0≤(q:ℝ)^(L-1) by positivity)
  apply le_of_mul_le_mul_left (a:=(L:ℝ)) _ ln
  nlinarith only [h,coeff,rest]

end Erdos142PopularPeriods
