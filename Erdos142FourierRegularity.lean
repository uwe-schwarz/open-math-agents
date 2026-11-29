import Erdos142FourierIncrement
import Erdos142DensityCells

/-! Fourier regularity on consecutive integer cells inside a polynomial-length progression. -/

open Finset Erdos142FourierIncrement Erdos142DensityCells
open scoped Classical
namespace Erdos142FourierRegularity

/-- Indices of points in an arithmetic progression which belong to `S`. -/
def slice (S : Finset ℕ) (a q n : ℕ) : Finset ℕ :=
  (range n).filter (fun x => a+x*q∈S)

/-- The local mask in cell `i`, translated to the origin. -/
def cellMask (S : Finset ℕ) (L i : ℕ) : Finset ℕ := slice S (i*L) 1 L

noncomputable def density (S : Finset ℕ) (n : ℕ) : ℝ := S.card/n

/-- Lower density and absolute Fourier-uniformity in one full cell. -/
def Good (S : Finset ℕ) (L i : ℕ) (δ η : ℝ) : Prop :=
  δ*L ≤ (cellMask S L i).card ∧ ∀ θ : ℝ,
    ‖coefficient (balanced (cellMask S L i) (density (cellMask S L i) L)) L θ‖ ≤ η*L

private theorem slice_sub (S : Finset ℕ) (a q n : ℕ) : slice S a q n ⊆ range n :=
  filter_subset _ _

theorem density_mul (S : Finset ℕ) {n : ℕ} (hn : 0<n) : density S n*n = S.card :=
  div_mul_cancel₀ _ (by exact_mod_cast hn.ne')

private theorem density_le_one {S : Finset ℕ} {n : ℕ} (hS : S⊆range n) (hn : 0<n) :
    density S n≤1 := by
  apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
  simpa using (show (S.card:ℝ)≤n by exact_mod_cast (card_le_card hS).trans_eq (card_range _))

private theorem slice_comp (S : Finset ℕ) (a q n b r t : ℕ) (hend : b+(t-1)*r<n) :
    slice (slice S a q n) b r t = slice S (a+b*q) (r*q) t := by
  ext x
  simp only [slice,mem_filter,mem_range]
  have hlen (hx : x<t) : b+x*r<n :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : x≤t-1)) _) hend
  rw [show a+(b+x*r)*q=a+b*q+x*(r*q) by ring]
  grind

private theorem cell_mass (S : Finset ℕ) (L i : ℕ) : (cellMask S L i).card = mass S (i*L) L := by
  have h := sum_Ico_eq_sum_range (fun x => if x∈S then (1:ℕ) else 0) (i*L) (i*L+L)
  simp only [Nat.add_sub_cancel_left,sum_boole,Nat.cast_id] at h
  simpa [cellMask,slice,mass,filter_mem_eq_inter,inter_comm] using h.symm

private theorem mass_initial {S : Finset ℕ} {n : ℕ} (hS : S⊆range n) : mass S 0 n = S.card := by
  simp [mass,inter_eq_left.mpr hS]

/-- The frequencies or dense cells give a restart; otherwise only few cells fail. -/
private theorem few_bad {S : Finset ℕ} {n L : ℕ} {α δ η Δ κ : ℝ}
    (hS : S⊆range n) (hn : 0<n) (hL : L=n.sqrt) (hΔ : 0<Δ)
    (hκ : 0≤κ) (hbudget : 1000*κ ≤ Δ/2) (hlarge : 4000 ≤ Δ*L)
    (upper : ∀ i<L, ((cellMask S L i).card:ℝ)≤(density S n+κ)*L)
    (low : ∀ i<L, ¬Good S L i (α-δ) η → ((cellMask S L i).card:ℝ)≤(density S n-Δ)*L) :
    1000 * ((range L).filter (fun i => ¬Good S L i (α-δ) η)).card ≤ L := by
  classical
  let bad := (range L).filter (fun i => ¬Good S L i (α-δ) η)
  let d := density S n
  have hd : 0≤d := by dsimp [d,density]; positivity
  have hLL : L*L≤n := hL ▸ Nat.sqrt_le n
  have hlen : n < (L+1)*(L+1) := hL ▸ Nat.lt_succ_sqrt n
  have hrem : n-L*L≤2*L := by nlinarith only [hlen, Nat.sub_add_cancel hLL]
  have hpt (i : ℕ) (hi : i∈range L) : ((cellMask S L i).card:ℝ) ≤
      (d+κ)*L - (if ¬Good S L i (α-δ) η then (1:ℝ) else 0)*(Δ*L) := by
    have hi' := mem_range.mp hi
    by_cases hp : Good S L i (α-δ) η
    · simpa [hp,d] using upper i hi'
    · simp only [hp,not_false_eq_true,ite_true,one_mul]
      nlinarith only [low i hi' hp, mul_nonneg hκ (Nat.cast_nonneg L : (0:ℝ)≤L)]
  have hsum := sum_le_sum hpt
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,←sum_mul,sum_boole] at hsum
  have hreal : (∑ i ∈ range L, ((cellMask S L i).card:ℝ)) = mass S 0 (L*L) := by
    exact_mod_cast (by simpa only [cell_mass,zero_add] using sum_cell_mass S 0 L L)
  rw [hreal] at hsum
  have htot := mass_add S 0 (L*L) (n-L*L)
  rw [Nat.add_sub_of_le hLL,mass_initial hS,zero_add] at htot
  have htail := (mass_le_width S (L*L) (n-L*L)).trans hrem
  have hcast : (S.card:ℝ) ≤ (mass S 0 (L*L):ℝ)+2*L := by exact_mod_cast (by omega : S.card ≤ mass S 0 (L*L)+2*L)
  have hglobal : d*((L:ℝ)*L) ≤ S.card := (mul_le_mul_of_nonneg_left (by exact_mod_cast hLL) hd).trans_eq (density_mul S hn)
  change (mass S 0 (L*L):ℝ) ≤ L*((d+κ)*L)-(bad.card:ℝ)*(Δ*L) at hsum
  by_contra! hfail
  have hf : (L:ℝ)<1000*(bad.card:ℝ) := by exact_mod_cast hfail
  have hL₀ : 0<(L:ℝ) := by by_contra! hh; nlinarith only [hh,hlarge,mul_nonpos_of_nonneg_of_nonpos hΔ.le hh]
  have hneg : ((bad.card:ℝ)*Δ - κ*L-2)*L ≤ 0 := by nlinarith only [hglobal,hcast,hsum]
  have hcharge := nonpos_of_mul_nonpos_left hneg hL₀
  have hsp := mul_lt_mul_of_pos_right hf hΔ
  have hcut := mul_le_mul_of_nonneg_right hbudget hL₀.le
  nlinarith only [hcharge,hsp,hcut,hlarge]

private theorem one_step {S : Finset ℕ} {n T U : ℕ} {α δ η Δ κ : ℝ}
    (hS : S⊆range n) (hα : α≤density S n) (hη : 0<η) (hη1 : η≤1)
    (hΔ : 0<Δ) (hΔδ : Δ≤δ) (hΔη : Δ≤η/16) (hκ : 0≤κ) (hbudget : 1000*κ≤Δ/2)
    (hU : 200≤η*U) (hT : 0<T) (hsize : (U*T)^4≤n) (hlarge : 4000≤Δ*T) :
    1000*((range n.sqrt).filter (fun i => ¬Good S n.sqrt i (α-δ) η)).card≤n.sqrt ∨
      ∃ b r t : ℕ, 0<r ∧ b+(t-1)*r<n ∧ T≤t ∧
        density S n+κ≤density (slice S b r t) t := by
  classical
  let L := n.sqrt
  let d := density S n
  have hUpos : 0<U := by by_contra! h; have h' := Nat.eq_zero_of_le_zero h; norm_num [h'] at hU
  have hUT : U*T ≤ L.sqrt := by
    apply Nat.le_sqrt.mpr
    apply Nat.le_sqrt.mpr
    convert hsize using 1; ring
  have hUTF : T≤U*T := Nat.le_mul_of_pos_left _ hUpos
  have hLs : 0<L.sqrt := hT.trans_le (hUTF.trans hUT)
  have hLsp := Nat.sqrt_le L
  have hSL : L.sqrt≤L := (Nat.le_mul_of_pos_left _ hLs).trans hLsp
  have hTL := hUTF.trans (hUT.trans hSL)
  have hL := hT.trans_le hTL
  have hLL : L*L≤n := Nat.sqrt_le n
  have hn := (Nat.mul_pos hL hL).trans_le hLL
  have hL' : (0:ℝ)<L := by exact_mod_cast hL
  have hlarge' := hlarge.trans (mul_le_mul_of_nonneg_left (show (T:ℝ)≤L by exact_mod_cast hTL) hΔ.le)
  have hcell (i : ℕ) (hi : i<L) : (i+1)*L≤n := (Nat.mul_le_mul_right L hi).trans hLL
  by_cases hheavy : ∃ i<L, d+κ≤density (cellMask S L i) L
  · obtain ⟨i,hi,hinc⟩ := hheavy
    right
    refine ⟨i*L,1,L,by decide,?_,hTL,hinc⟩
    have h := hcell i hi; rw [Nat.succ_mul] at h
    omega
  have hu (i : ℕ) (hi : i<L) : ((cellMask S L i).card:ℝ)≤(d+κ)*L := by
    have h : density (cellMask S L i) L≤d+κ := le_of_not_ge fun hh => hheavy ⟨i,hi,hh⟩
    exact (div_le_iff₀ hL').mp h
  by_cases hbad : ∃ i<L, (d-Δ)*L≤((cellMask S L i).card:ℝ) ∧
      ∃ θ : ℝ, η*L < ‖coefficient (balanced (cellMask S L i) (density (cellMask S L i) L)) L θ‖
  · obtain ⟨i,hi,hd,θ,hc⟩ := hbad
    have hqsize' : (U:ℝ)*T≤L.sqrt := by exact_mod_cast hUT
    have hqsize : 200*(T:ℝ)≤η*L.sqrt := by
      have ht := mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg T : (0:ℝ)≤T)
      have hq := mul_le_mul_of_nonneg_left hqsize' hη.le
      nlinarith only [ht,hq]
    have hT' : (1:ℝ)≤T := by exact_mod_cast hT
    obtain ⟨a,q,t,hq,_,ht,hlen,ha,hinc⟩ := density_increment_sqrt (cellMask S L i)
      (slice_sub _ _ _ _) hη hη1 (by linarith) (density_mul _ hL) hc.le
    have hlength : T≤t := by exact_mod_cast (by linarith : (T:ℝ)≤t)
    have htail : a+(t-1)*q<L := by
      have he : t-1+1=t := by omega
      have hs : q*t=(t-1)*q+q := calc
        _ = q*((t-1)+1) := congrArg (q*·) he.symm
        _ = _ := by ring
      omega
    have he := slice_comp S (i*L) 1 L a q t htail
    change slice (cellMask S L i) a q t = _ at he
    simp only [Nat.mul_one] at he
    change (density (cellMask S L i) L+η/4)*t ≤ ((slice (cellMask S L i) a q t).card:ℝ) at hinc
    rw [he] at hinc
    have hδ' := (le_div_iff₀ hL').mpr hd
    have hgain : d+κ ≤ density (cellMask S L i) L+η/4 := by
      change d-Δ≤density (cellMask S L i) L at hδ'
      linarith
    right
    refine ⟨i*L+a,q,t,hq,?_,hlength,hgain.trans ((le_div_iff₀ (by exact_mod_cast ht : (0:ℝ)<t)).mpr hinc)⟩
    have hi' := hcell i hi; rw [Nat.succ_mul] at hi'; omega
  left
  apply few_bad hS hn rfl hΔ hκ hbudget hlarge' hu
  intro i hi hg
  by_contra! hc
  apply hg
  refine ⟨?_,?_⟩
  · apply le_trans _ hc.le
    apply mul_le_mul_of_nonneg_right _ hL'.le
    change α-δ ≤ density S n - Δ
    linarith
  · intro θ
    by_contra! hθ
    exact hbad ⟨i,hi,hc.le,θ,hθ⟩

private lemma identity_slice {S : Finset ℕ} {n : ℕ} (hS : S⊆range n) : slice S 0 1 n=S := by
  ext x
  simp only [slice,mem_filter,mem_range,Nat.mul_one,Nat.zero_add]
  exact ⟨And.right, fun hx => ⟨mem_range.mp (hS hx),hx⟩⟩

private theorem iterate (j T U : ℕ) {α δ η Δ κ : ℝ} (hη : 0<η) (hη1 : η≤1)
    (hΔ : 0<Δ) (hΔδ : Δ≤δ) (hΔη : Δ≤η/16) (hκ : 0≤κ) (hbudget : 1000*κ≤Δ/2)
    (hU : 200≤η*U) (hT : 0<T) (hTU : U^4≤T) (hlarge : 4000≤Δ*T)
    (n : ℕ) (hn : T^(5^j)≤n) (S : Finset ℕ) (hS : S⊆range n)
    (hα : α≤density S n) (hstop : 1 < density S n+j*κ) :
    ∃ a q l : ℕ, 0<q ∧ a+(l-1)*q<n ∧ T≤l ∧ α≤density (slice S a q l) l ∧
      1000*((range l.sqrt).filter (fun i => ¬Good (slice S a q l) l.sqrt i (α-δ) η)).card≤l.sqrt := by
  induction j generalizing S n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hstop
    exact False.elim ((not_lt.mpr (density_le_one hS ((pow_pos hT _).trans_le hn))) hstop)
  | succ j ih =>
    let K := T^(5^j)
    have hTK : T≤K := Nat.le_pow (pow_pos (by decide) _)
    have hUK := hTU.trans hTK
    have hsize : (U*K)^4≤n := calc
      _ = U^4*K^4 := mul_pow U K 4
      _ ≤ K*K^4 := Nat.mul_le_mul_right _ hUK
      _ = K^5 := by ring
      _ = T^(5^(j+1)) := by rw [pow_succ 5 j, pow_mul]
      _ ≤ _ := hn
    have hKlarge := hlarge.trans (mul_le_mul_of_nonneg_left (show (T:ℝ)≤K by exact_mod_cast hTK) hΔ.le)
    rcases one_step hS hα hη hη1 hΔ hΔδ hΔη hκ hbudget hU (hT.trans_le hTK) hsize hKlarge with hg|hnext
    · have hlen := (Nat.le_pow (pow_pos (by decide : 0<5) (j+1)) : T≤T^(5^(j+1))).trans hn
      have hid := identity_slice hS
      exact ⟨0,1,n,by decide,by have := hT.trans_le hlen; omega,hlen,by simpa only [hid] using hα,by simpa only [hid] using hg⟩
    · obtain ⟨b,r,t,hr,hend,ht,hgain⟩ := hnext
      let A := slice S b r t
      have hsub : A ⊆ range t := slice_sub _ _ _ _
      have hα' : α≤density A t := by change α≤density (slice S b r t) t; linarith
      have hstop' : 1<density A t+j*κ := by
        change 1<density (slice S b r t) t+j*κ
        push_cast at hstop
        linarith
      obtain ⟨a,q,l,hq,ha,hl,hd,hg⟩ := ih t ht A hsub hα' hstop'
      have he := slice_comp S b r t a q l ha
      change slice A a q l = _ at he
      rw [he] at hd hg
      have hle := Nat.mul_le_mul_right r (show a+(l-1)*q≤t-1 by omega)
      refine ⟨b+a*r,q*r,l,Nat.mul_pos hq hr,?_,hl,hd,hg⟩
      calc
        _ = b+(a+(l-1)*q)*r := by ring
        _ ≤ b+(t-1)*r := Nat.add_le_add_left hle _
        _ < _ := hend

/-- For fixed tolerances, an interval of length `N≥T^E` has an arithmetic
subprogression of length at least `T` with at most one in a thousand cells failing.
The number and width of its full cells both equal the floor of the square root. -/
theorem exists_regular_slice {α δ η : ℝ} (hδ : 0<δ) (hη : 0<η) (hη1 : η≤1) :
    ∃ E T₀ : ℕ, 0<E ∧ ∀ T≥T₀, ∀ N≥T^E, ∀ S : Finset ℕ, S⊆range N → α≤density S N →
    ∃ a q n : ℕ, 0<q ∧ a+(n-1)*q<N ∧ T≤n ∧ α≤density (slice S a q n) n ∧
      1000*((range n.sqrt).filter (fun i => ¬Good (slice S a q n) n.sqrt i (α-δ) η)).card≤n.sqrt := by
  let Δ := min δ (η/16)
  have hΔ : 0<Δ := lt_min hδ (by positivity)
  let κ := Δ/4000
  have hκ : 0<κ := by dsimp [κ]; positivity
  obtain ⟨U,hU⟩ := exists_nat_gt (200/η)
  obtain ⟨V,hV⟩ := exists_nat_gt (4000/Δ)
  obtain ⟨J,hJ⟩ := exists_nat_gt ((1-α)/κ)
  refine ⟨5^J,U^4+V+1,pow_pos (by decide) _,?_⟩
  intro T hT N hN S hS hα
  have hl := (div_lt_iff₀ hΔ).mp (hV.trans_le (show (V:ℝ)≤T by exact_mod_cast (by omega : V≤T)))
  have hbudget : 1000*κ≤Δ/2 := by dsimp [κ]; linarith
  have hU' : 200≤η*U := by have := (div_lt_iff₀ hη).mp hU; linarith
  have hl' : 4000≤Δ*T := by linarith
  have hstop : 1<density S N+J*κ := by have := (div_lt_iff₀ hκ).mp hJ; linarith
  exact iterate J T U hη hη1 hΔ (min_le_left ..) (min_le_right ..) hκ.le hbudget hU'
    (by omega) (by omega) hl' N hN S hS hα hstop

end Erdos142FourierRegularity
