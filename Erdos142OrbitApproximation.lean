import Erdos142FourierPairs
import Erdos142OrbitIndependence
import Erdos142BohrGeometry

/-! Simultaneous approximation of prescribed circle phases by a cyclic character,
assuming there are no short integer relations among the frequencies. -/
noncomputable section
namespace Erdos142OrbitApproximation
open Finset
open scoped ComplexConjugate

variable {p : ℕ} [NeZero p]

private theorem character_parseval {I : Type*} [Fintype I] (v : I → ZMod p)
    (inj : Function.Injective v) (c : I → ℂ) :
    ∑ x : ZMod p, ‖∑ j, c j * ZMod.stdAddChar (v j*x)‖^2 =
      (p : ℝ) * ∑ j, ‖c j‖^2 := by
  classical
  let w : I → ZMod p := fun j => -v j
  have wi : Function.Injective w := fun i j h => inj (neg_injective h)
  let f : ZMod p → ℂ := fun z => ∑ j, if z = w j then c j else 0
  have coeff (j : I) : f (w j) = c j := by simp [f, wi.eq_iff]
  have outside (z : ZMod p) (hz : z ∉ univ.image w) : f z = 0 := by
    have h (i : I) : z ≠ w i := fun e => hz (e ▸ mem_image_of_mem w (mem_univ i))
    simp [f,h]
  have tr (x : ZMod p) : ZMod.dft f x = ∑ j, c j * ZMod.stdAddChar (v j*x) := by
    rw [ZMod.dft_apply, ← sum_subset (subset_univ (univ.image w))
      (fun z _ hz => by rw [outside z hz,smul_zero])]
    rw [sum_image (fun _ _ _ _ e => wi e)]
    simp only [coeff,smul_eq_mul,w,neg_mul,neg_neg]
    simp only [mul_comm]
  have en : Erdos142FourierPairs.energy f = ∑ j, ‖c j‖^2 := by
    unfold Erdos142FourierPairs.energy
    rw [← sum_subset (subset_univ (univ.image w))
      (fun z _ hz => by rw [outside z hz]; simp)]
    rw [sum_image (fun _ _ _ _ e => wi e)]
    simp only [coeff]
  have hh := Erdos142FourierPairs.energy_dft f
  rw [en] at hh
  simpa only [Erdos142FourierPairs.energy,tr] using hh

/-- The coefficient box used in the simultaneous approximation theorem. -/
def IndependentTo {d : ℕ} (freq : Fin d → ZMod p) (K : ℕ) : Prop :=
  ∀ c : Fin d → ℤ, (∀ i, (c i).natAbs ≤ K) →
    ∑ i, (c i : ZMod p) * freq i = 0 → ∀ i, c i = 0

private def index {d K : ℕ} (freq : Fin d → ZMod p) (s : Fin d → Fin (K+1)) : ZMod p :=
  ∑ i, ((s i).val : ZMod p)*freq i

omit [NeZero p] in
private theorem index_inj {d K : ℕ} {freq : Fin d → ZMod p} (hi : IndependentTo freq K) :
    Function.Injective (index (K := K) freq) := by
  intro a b h
  let c : Fin d → ℤ := fun i => ((a i).val : ℤ) - (b i).val
  have bd (i : Fin d) : (c i).natAbs ≤ K := by
    have ha := (a i).isLt
    have hb := (b i).isLt
    dsimp [c]
    omega
  have vz : ∑ i, (c i : ZMod p)*freq i = 0 := by
    simpa only [c,Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib,index,sub_eq_zero] using h
  funext i
  apply Fin.ext
  have e := hi c bd vz i
  dsimp [c] at e
  omega

def poly {K : ℕ} (w : Fin (K+1) → ℂ) (z : ℂ) : ℂ := ∑ r, w r * z^r.val

private theorem char_sum {ι : Type*} (S : Finset ι) (f : ι → ZMod p) :
    ZMod.stdAddChar (∑ i ∈ S, f i) = ∏ i ∈ S, ZMod.stdAddChar (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [hi,AddChar.map_add_eq_mul,ih]

theorem product_parseval {d K : ℕ} {freq : Fin d → ZMod p}
    (hi : IndependentTo freq K) (w : Fin d → Fin (K+1) → ℂ) :
    ∑ x : ZMod p, ∏ i, ‖poly (w i) (ZMod.stdAddChar (freq i*x))‖^2 =
      (p : ℝ) * ∏ i, ∑ r, ‖w i r‖^2 := by
  classical
  have eval (x : ZMod p) : ∏ i, poly (w i) (ZMod.stdAddChar (freq i*x)) =
      ∑ a : Fin d → Fin (K+1), (∏ i, w i (a i))* ZMod.stdAddChar (index freq a*x) := by
    rw [show (∏ i,poly (w i) (ZMod.stdAddChar (freq i*x))) =
      ∑ a : Fin d → Fin (K+1), ∏ i, (w i (a i)*ZMod.stdAddChar (freq i*x)^(a i).val)
      from Fintype.prod_sum _]
    apply sum_congr rfl
    intro a _
    rw [prod_mul_distrib,index,sum_mul,char_sum]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [mul_assoc, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  simp_rw [prod_pow, ← norm_prod, eval]
  rw [character_parseval _ (index_inj hi)]
  congr 1
  rw [Fintype.prod_sum]
  simp only [norm_prod,prod_pow]

def bulk (K : ℕ) (t : ℂ) (r : Fin (K+1)) : ℂ :=
  if r.val < K then (conj t)^r.val else 0

def edge (K : ℕ) (t : ℂ) (r : Fin (K+1)) : ℂ :=
  (if r = 0 then 1 else 0) - (if r = Fin.last K then (conj t)^K else 0)

theorem bulk_eval (K : ℕ) (t z : ℂ) :
    poly (bulk K t) z = ∑ i ∈ range K, (conj t*z)^i := by
  rw [poly,Fin.sum_univ_castSucc,← Fin.sum_univ_eq_sum_range]
  simp [bulk,Fin.val_castSucc,mul_pow]

theorem bulk_energy (K : ℕ) (t : ℂ) (ht : ‖t‖=1) :
    ∑ r, ‖bulk K t r‖^2 = (K : ℝ) := by
  rw [Fin.sum_univ_castSucc]
  simp [bulk,Fin.val_castSucc,norm_pow,ht]

private theorem edge_eval (K : ℕ) (t z : ℂ) :
    poly (edge K t) z = 1 - (conj t*z)^K := by
  simp [poly,edge,sub_mul,sum_sub_distrib,ite_mul,mul_pow]

theorem edge_energy (K : ℕ) (hK : 0<K) (t : ℂ) (ht : ‖t‖=1) :
    ∑ r, ‖edge K t r‖^2 = (2 : ℝ) := by
  have ne : (0 : Fin (K+1)) ≠ Fin.last K := fun e => by
    have hh := congrArg Fin.val e
    simp at hh
    omega
  have val (r : Fin (K+1)) : ‖edge K t r‖^2 =
      (if r=0 then 1 else 0) + (if r=Fin.last K then 1 else 0 : ℝ) := by
    by_cases h : r=0
    · simp [edge,h,ne]
    · by_cases h' : r=Fin.last K <;> simp [edge,h,h',hK.ne',norm_pow,ht]
  simp [val,sum_add_distrib]
  norm_num

theorem edge_telescope (K : ℕ) (t z : ℂ) (ht : ‖t‖=1) :
    ‖poly (edge K t) z‖^2 = ‖z-t‖^2 * ‖poly (bulk K t) z‖^2 := by
  have t1 : t*conj t = 1 := by rw [Complex.mul_conj',ht]; norm_num
  have eq : t*(1-conj t*z) = t-z := by rw [mul_sub,mul_one,←mul_assoc,t1,one_mul]
  have ne : ‖1-conj t*z‖=‖z-t‖ := by
    have he := congrArg norm eq
    simpa [norm_mul,ht,norm_sub_rev t z] using he
  rw [edge_eval,bulk_eval,←geom_sum_mul_neg,norm_mul,mul_pow,ne,mul_comm]

theorem replace_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (f : ι→ℝ) (v : ℝ) :
    (∏ i, if i=j then v else f i) = v*∏ i ∈ univ.erase j, f i := by
  rw [←mul_prod_erase _ _ (mem_univ j)]
  simp only [ite_true,eq_self]
  congr 1
  apply prod_congr rfl
  intro i hi
  simp [(mem_erase.mp hi).1]

/-- The product of unnormalized active Fejér kernels. -/
def fejer {d : ℕ} (freq : Fin d → ZMod p) (K : ℕ) (θ : Fin d → ℂ) (x : ZMod p) : ℝ :=
  ∏ i, ‖poly (bulk K (θ i)) (ZMod.stdAddChar (freq i*x))‖^2

theorem fejer_mass {d K : ℕ} {freq : Fin d → ZMod p} (hi : IndependentTo freq K)
    (θ : Fin d → ℂ) (unit : ∀ i, ‖θ i‖=1) :
    (∑ x,fejer freq K θ x)=(p:ℝ)*K^d := by
  simpa only [fejer,bulk_energy K _ (unit _),prod_const,card_univ,Fintype.card_fin]
    using product_parseval hi (fun i => bulk K (θ i))

theorem fejer_moment {d K : ℕ} {freq : Fin d → ZMod p} (hK : 0<K)
    (hi : IndependentTo freq K) (θ : Fin d → ℂ) (unit : ∀ i, ‖θ i‖=1) (j : Fin d) :
    (K:ℝ)*(∑ x, ‖ZMod.stdAddChar (freq j*x)-θ j‖^2 * fejer freq K θ x) =
      2*∑ x,fejer freq K θ x := by
  classical
  let z (i : Fin d) (x : ZMod p) := ZMod.stdAddChar (freq i*x)
  let w (x : ZMod p) := fejer freq K θ x
  let e (i : Fin d) (x : ZMod p) := ‖z i x-θ i‖^2
  change (K:ℝ)*(∑ x,e j x*w x)=2*∑ x,w x
  let u (i : Fin d) := if i=j then edge K (θ i) else bulk K (θ i)
  have ev (x : ZMod p) : (∏ i, ‖poly (u i) (z i x)‖^2) = e j x*w x := by
    calc
      _ = ∏ i, if i=j then ‖poly (edge K (θ j)) (z j x)‖^2
              else ‖poly (bulk K (θ i)) (z i x)‖^2 := by
                apply prod_congr rfl
                intro i _
                by_cases eq : i=j <;> simp [u,eq]
      _ = _ := by
        rw [replace_prod,edge_telescope _ _ _ (unit j)]
        dsimp only [w,fejer,e]
        rw [← mul_prod_erase _ (fun i => ‖poly (bulk K (θ i)) (z i x)‖^2) (mem_univ j)]
        ring
  have co (i : Fin d) : (∑ r, ‖u i r‖^2) = if i=j then 2 else (K:ℝ) := by
    by_cases eq : i=j
    · simp [u,eq,edge_energy K hK _ (unit _)]
    · simp [u,eq,bulk_energy K _ (unit _)]
  have h := product_parseval hi u
  change (∑ x, ∏ i, ‖poly (u i) (z i x)‖^2) = _ at h
  simp_rw [ev,co] at h
  rw [replace_prod] at h
  have total := product_parseval hi (fun i => bulk K (θ i))
  change (∑ x, w x) = _ at total
  simp_rw [bulk_energy K _ (unit _)] at total
  rw [← mul_prod_erase _ (fun _ : Fin d => (K:ℝ)) (mem_univ j)] at total
  rw [h,total]
  ring

/-- Some character has total squared phase error at most twice the dimension
divided by the bandwidth. -/
theorem simultaneous_energy {d K : ℕ} (freq : Fin d → ZMod p) (hK : 0<K)
    (hi : IndependentTo freq K) (θ : Fin d → ℂ) (unit : ∀ i, ‖θ i‖=1) :
    ∃ x : ZMod p, (K : ℝ)*(∑ i, ‖ZMod.stdAddChar (freq i*x)-θ i‖^2) ≤ 2*d := by
  classical
  let z (i : Fin d) (x : ZMod p) := ZMod.stdAddChar (freq i*x)
  let w (x : ZMod p) := ∏ i, ‖poly (bulk K (θ i)) (z i x)‖^2
  let e (i : Fin d) (x : ZMod p) := ‖z i x-θ i‖^2
  have w0 (x : ZMod p) : 0 ≤ w x := prod_nonneg fun _ _ => sq_nonneg _
  have mass : (∑ x, w x) = (p:ℝ)*K^d := by
    simpa only [w,z,bulk_energy K _ (unit _),prod_const,card_univ,Fintype.card_fin]
      using product_parseval hi (fun i => bulk K (θ i))
  have moment (j : Fin d) : (K:ℝ)*(∑ x, e j x*w x) = 2*∑ x,w x :=
    fejer_moment hK hi θ unit j
  have all : ∑ x, ((K:ℝ)*(∑ i,e i x))*w x = (2*d:ℝ)*∑ x,w x := by
    calc
      _ = ∑ i, (K:ℝ)*(∑ x,e i x*w x) := by
        simp only [mul_sum,sum_mul,mul_assoc]
        rw [sum_comm]
      _ = _ := by simp [moment]; ring
  have masspos : 0<∑ x,w x := by
    rw [mass]
    have hp := NeZero.pos p
    positivity
  obtain ⟨y,_,hy⟩ := (sum_pos_iff_of_nonneg (fun x _ => w0 x)).mp masspos
  by_contra! bad
  have lt : (∑ x,(2*d:ℝ)*w x) < ∑ x, ((K:ℝ)*(∑ i,e i x))*w x := by
    apply sum_lt_sum
    · exact fun x _ => mul_le_mul_of_nonneg_right (bad x).le (w0 x)
    · exact ⟨y,mem_univ y,mul_lt_mul_of_pos_right (bad y) hy⟩
  rw [←mul_sum,all] at lt
  exact lt_irrefl _ lt

/-- All target phases can be approximated to chordal distance δ simultaneously. -/
theorem simultaneous {d K : ℕ} (freq : Fin d → ZMod p) (hK : 0<K)
    (hi : IndependentTo freq K) (θ : Fin d → ℂ) (unit : ∀ i, ‖θ i‖=1)
    {δ : ℝ} (hδ : 0<δ) (large : 2*(d:ℝ) ≤ K*δ^2) :
    ∃ x : ZMod p, ∀ i, ‖ZMod.stdAddChar (freq i*x)-θ i‖ ≤ δ := by
  obtain ⟨x,hx⟩ := simultaneous_energy freq hK hi θ unit
  refine ⟨x,fun i => ?_⟩
  have hh := single_le_sum (s:=univ)
    (f:=fun j => ‖ZMod.stdAddChar (freq j*x)-θ j‖^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  have hK' : (0:ℝ)<K := by exact_mod_cast hK
  have small := (mul_le_mul_iff_right₀ hK').mp (hx.trans large)
  exact (sq_le_sq₀ (norm_nonneg _) hδ.le).mp (hh.trans small)


/-- Prescribe phases on any proper subset of a prime-order multiplicative orbit.
Translating the exponent indices places an omitted power at the final exponent. -/
theorem prime_orbit {p h K : ℕ} [Fact p.Prime] (hh : h.Prime) {g : ZMod p}
    (hg : IsPrimitiveRoot g h) (sites : Finset (ZMod h)) (proper : sites.card<h)
    (θ : sites → ℂ) (unit : ∀ e, ‖θ e‖=1) (hK : 0<K) {δ : ℝ} (hδ : 0<δ)
    (width : 2*((h-1:ℕ):ℝ) ≤ K*δ^2) (large : ((h-1)*K)^(h-1)<p) :
    ∃ x : ZMod p, ∀ e : sites, ‖ZMod.stdAddChar (g^e.val.val*x)-θ e‖≤δ := by
  classical
  let _ : NeZero h := ⟨hh.ne_zero⟩
  obtain ⟨missing,_,omitted⟩ := exists_mem_notMem_of_card_lt_card
    (s:=sites) (t:=(univ : Finset (ZMod h))) (by simpa using proper)
  let t : ZMod h := ((h-1 : ℕ) : ZMod h)-missing
  let param (i : Fin (h-1)) : ZMod h := (i.val:ZMod h)-t
  let target (i : Fin (h-1)) := if mem : param i∈sites then θ ⟨param i,mem⟩ else 1
  have ut (i : Fin (h-1)) : ‖target i‖=1 := by
    dsimp only [target]
    split_ifs <;> simp [unit]
  have indep : IndependentTo (fun i : Fin (h-1) => g^i.val) K := by
    apply Erdos142OrbitIndependence.bounded_independent hh.pos hg (le_of_eq (Nat.totient_prime hh).symm)
    rwa [Nat.totient_prime hh]
  obtain ⟨x,hx⟩ := simultaneous _ hK indep target ut hδ width
  refine ⟨g^t.val*x,fun e => ?_⟩
  have not_last : e.val+t≠((h-1:ℕ):ZMod h) := by
    intro eq
    have same : e.val=missing := by
      dsimp only [t] at eq
      linear_combination eq
    exact omitted (same ▸ e.property)
  have head : (e.val+t).val<h-1 := by
    have h1 := ZMod.val_lt (e.val+t)
    have h2 := hh.pos
    by_contra! bad
    have eq : (e.val+t).val=h-1 := by omega
    apply not_last
    rw [←eq,ZMod.natCast_zmod_val]
  let i : Fin (h-1) := ⟨(e.val+t).val,head⟩
  have inv : param i=e.val := by simp [i,param]
  have targ : target i=θ e := by simp [target,inv,e.property]
  have fre : g^i.val=g^e.val.val*g^t.val := by
    dsimp only [i]
    rw [ZMod.val_add,←pow_add]
    simpa only [←hg.eq_orderOf] using pow_mod_orderOf g (e.val.val+t.val)
  simpa only [targ,fre,mul_assoc] using hx i


/-- One approximating character yields an entire translate of a Bohr set.
The number of successful translations has an exponential dependence on the
number of prescribed phases even when the Fejér bandwidth grows with it. -/
theorem many_nearby {ι : Type*} [Fintype ι] (freq : ι→ZMod p) (θ : ι→ℂ)
    {ε r : ℝ} (hr : 0<r) (hr1 : r≤1) (t : ZMod p)
    (near : ∀ i, ‖ZMod.stdAddChar (freq i*t)-θ i‖≤ε) :
    ∃ S : Finset (ZMod p), (r/4)^(Fintype.card ι)*(p:ℝ) ≤ S.card ∧
      ∀ x∈S, ∀ i, ‖ZMod.stdAddChar (freq i*x)-θ i‖≤ε+2*Real.pi*r := by
  classical
  let Γ := univ.image freq
  let B := Erdos142BohrGeometry.bohr Γ r
  let S := B.image (t+·)
  have card : S.card = B.card := card_image_of_injective _ (add_right_injective t)
  refine ⟨S,?_,?_⟩
  · rw [card]
    have le : Γ.card ≤ Fintype.card ι := (card_image_le).trans_eq card_univ
    have pw := pow_le_pow_of_le_one (show 0≤r/4 by positivity)
      (show r/4≤1 by linarith) le
    exact (mul_le_mul_of_nonneg_right pw (by positivity)).trans
      (Erdos142BohrGeometry.card_lower Γ hr hr1)
  · intro x hx i
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have ey := Erdos142BohrGeometry.character_bound (mem_image_of_mem freq (mem_univ i)) hy
    rw [mul_add,AddChar.map_add_eq_mul]
    let c := ZMod.stdAddChar (freq i*t)
    let z := ZMod.stdAddChar (freq i*y)
    change ‖c*z-θ i‖≤_
    calc
      ‖c*z-θ i‖ = ‖(c-θ i)+c*(z-1)‖ := by congr 1; ring
      _ ≤ ‖c-θ i‖+‖c*(z-1)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul,show ‖c‖=1 from AddChar.norm_apply _ _,one_mul]
        exact add_le_add (near i) ey

end Erdos142OrbitApproximation
