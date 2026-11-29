import Erdos142DirectionTests
import Mathlib.Data.Fintype.BigOperators

/-! Independent cyclic shifts in guarded cells suppress a macroscopic
k-term progression by a k-th power of the cell density. -/
namespace Erdos142DirectionPhases
open Finset Erdos142General Erdos142General.Periodic Erdos142DirectionTests
open scoped Classical

private lemma all_shifts {n J k : ℕ} [NeZero n] (B : Finset (ZMod n))
    (v : Fin k → Fin J × ZMod n) (inj : Function.Injective (fun j => (v j).1)) :
    n^k*((univ : Finset (Fin J→ZMod n)).filter
      (fun φ => ∀j, (v j).2+φ (v j).1∈B)).card ≤ B.card^k*n^J := by
  classical
  let f (j : Fin k) := (v j).1
  let I := univ.image f
  have fi : Function.Injective f := inj
  have ic : I.card=k := by simp only [I,card_image_of_injective _ fi,card_univ,Fintype.card_fin]
  let z (i : Fin J) := if h : ∃j, f j=i then (v (Classical.choose h)).2 else 0
  have chosen (j : Fin k) : z (f j)=(v j).2 := by
    have h : ∃l, f l=f j := ⟨j,rfl⟩
    simp only [z,dite_eq_left h,inj (Classical.choose_spec h)]
  let mask (i : Fin J) := if i∈I then B.image (fun x => x-z i) else univ
  have sub : ((univ : Finset (Fin J→ZMod n)).filter (fun φ => ∀j, (v j).2+φ (v j).1∈B))⊆
      Fintype.piFinset mask := by
    intro φ hφ
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i∈I
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      simp only [mask,ite_eq_left hi,chosen]
      exact mem_image.mpr ⟨_,(mem_filter.mp hφ).2 j,by dsimp [f]; abel⟩
    · simp [mask,hi]
  have budget (i : Fin J) : (mask i).card=if i∈I then B.card else n := by
    by_cases hi : i∈I
    · simp only [mask,ite_eq_left hi,card_image_of_injective _ (fun _ _ e => sub_left_injective e)]
    · simp [mask,hi,ZMod.card]
  have hcount := card_le_card sub
  rw [Fintype.card_piFinset] at hcount
  simp_rw [budget] at hcount
  rw [Finset.prod_ite] at hcount
  have em : univ.filter (fun i => i∈I)=I := by ext; simp
  have co : univ.filter (fun i => i∉I)=Iᶜ := by ext; simp
  simp only [em,co,prod_const,card_compl,Fintype.card_fin,ic] at hcount
  have hj : k≤J := by simpa only [ic,Fintype.card_fin] using I.card_le_univ
  calc _ ≤ n^k*(B.card^k*n^(J-k)) := Nat.mul_le_mul_left _ hcount
       _ = B.card^k*(n^(J-k)*n^k) := by ring
       _ = B.card^k*n^J := by rw [←pow_add,Nat.sub_add_cancel hj]

private lemma choose_phase {ι : Type*} {n J k : ℕ} [NeZero n] (B : Finset (ZMod n))
    (E : Finset ι) (v : ι → Fin k → Fin J × ZMod n)
    (inj : ∀e∈E, Function.Injective (fun j => (v e j).1)) :
    ∃ φ : Fin J→ZMod n, n^k*(E.filter (fun e => ∀j, (v e j).2+φ (v e j).1∈B)).card
      ≤ E.card*B.card^k := by
  classical
  let bad (φ : Fin J→ZMod n) (e : ι) := ∀j, (v e j).2+φ (v e j).1∈B
  let cost φ := n^k*(E.filter (bad φ)).card
  have total : (∑φ, cost φ)≤n^J*(E.card*B.card^k) := calc
    _ = ∑φ : Fin J→ZMod n, ∑e∈E, n^k*(if bad φ e then 1 else 0 : ℕ) := by
      simp only [cost,←mul_sum,sum_boole,Nat.cast_id]
    _ = ∑e∈E, ∑φ : Fin J→ZMod n, n^k*(if bad φ e then 1 else 0 : ℕ) := sum_comm
    _ = ∑e∈E, n^k*((univ : Finset (Fin J→ZMod n)).filter (fun φ => bad φ e)).card := by
      simp only [←mul_sum,sum_boole,Nat.cast_id]
    _ ≤ ∑_e∈E, B.card^k*n^J := sum_le_sum (fun e he => all_shifts B _ (inj e he))
    _ = _ := by simp; ring
  obtain ⟨φ,_,best⟩ := (univ : Finset (Fin J→ZMod n)).exists_min_image cost univ_nonempty
  refine ⟨φ,Nat.le_of_mul_le_mul_left (c:=n^J) ?_ (pow_pos (NeZero.pos n) _)⟩
  calc _ = ∑_ψ : Fin J→ZMod n, cost φ := by simp [cost,bad,ZMod.card]
       _ ≤ ∑ψ, cost ψ := sum_le_sum best
       _ ≤ _ := total

/-- Exact alteration bound for long directions and a guarded cyclic word. -/
theorem cyclic_blocks {k n : ℕ} (hk : 0<k) (hn : 0<n) (H J : ℕ)
    (B : Finset (ZMod n)) (small : CyclicFree k H n B) (D : Finset ℕ) (far : ∀d∈D, n≤d) :
    ∃ A⊆range (J*(n+H)), FreeAt k (range (H+1) ∪ D) A ∧
      n^k*(J*B.card-A.card)≤J*n*D.card*B.card^k := by
  classical
  by_cases jzero : J=0
  · subst J
    exact ⟨∅,empty_subset _,fun a d _ hit => (notMem_empty _ (hit 0 hk)).elim,by simp⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero J := ⟨jzero⟩
  let Site := Fin J × ZMod n
  let w := n+H
  let loc (v : Site) := v.1.val*w+v.2.val
  have ltcell (z : ZMod n) : z.val < w := (ZMod.val_lt z).trans_le (by dsimp [w]; omega)
  have gap {i j : Fin J} (h : i.val<j.val) : i.val*w+w≤j.val*w := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right w h
  have injloc : Function.Injective loc := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eqn
    change i.val*w+x.val=j.val*w+y.val at eqn
    have eqi : i=j := by
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with l|e|l
      · have := gap l; have := ltcell x; omega
      · exact e
      · have := gap l; have := ltcell y; omega
    subst j
    exact Prod.ext rfl (ZMod.val_injective n (Nat.add_left_cancel eqn))
  let V := (univ : Finset Site).image loc
  have vsize : V.card=J*n := by simp [V,card_image_of_injective _ injloc,Site,ZMod.card]
  let which := Function.invFun loc
  have get (z : ℕ) (hz : z∈V) : loc (which z)=z := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    rw [show which (loc v)=v from Function.leftInverse_invFun injloc v]
  let E := (V ×ˢ D).filter fun p => ∀j<k, p.1+j*p.2∈V
  let v (p : ℕ×ℕ) (j : Fin k) := which (p.1+j.val*p.2)
  have rainbow (p : ℕ×ℕ) (hp : p∈E) : Function.Injective (fun j => (v p j).1) := by
    intro a b eqn
    have vv (j : Fin k) : loc (v p j)=p.1+j.val*p.2 := get _ ((mem_filter.mp hp).2 _ j.isLt)
    have strict {i j : Fin k} (l : i.val<j.val) (same : (v p i).1=(v p j).1) : False := by
      have one := vv i
      have two := vv j
      change (v p i).1.val*w+(v p i).2.val=_ at one
      change (v p j).1.val*w+(v p j).2.val=_ at two
      rw [same] at one
      have len := far p.2 (mem_product.mp (mem_filter.mp hp).1).2
      have smallz := ZMod.val_lt (v p j).2
      have delta := Nat.mul_le_mul_right p.2 l
      rw [Nat.succ_mul] at delta
      omega
    rcases lt_trichotomy a.val b.val with l|e|l
    · exact (strict l eqn).elim
    · exact Fin.ext e
    · exact (strict l eqn.symm).elim
  obtain ⟨φ,cheap⟩ := choose_phase B E v rainbow
  let bad := E.filter fun e => ∀j, (v e j).2+φ (v e j).1∈B
  let X := bad.image Prod.fst
  let f (p : Fin J × ZMod n) : Site := (p.1,p.2-φ p.1)
  have injf : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eqn
    change (i,x-φ i)=(j,y-φ j) at eqn
    obtain ⟨rfl,e⟩ := Prod.mk_inj.mp eqn
    exact Prod.ext rfl (sub_left_injective e)
  let S := (univ ×ˢ B).image (loc ∘ f)
  have sc : S.card=J*B.card := by simp [S,card_image_of_injective _ (injloc.comp injf)]
  have subV : S⊆V := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨f p,mem_univ _,rfl⟩
  have has (z : ℕ) (hz : z∈S) : (which z).2+φ (which z).1∈B := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    change (which (loc (f p))).2+φ (which (loc (f p))).1∈B
    rw [show which (loc (f p))=f p from Function.leftInverse_invFun injloc _]
    simp only [f,sub_add_cancel]
    exact (mem_product.mp hp).2
  refine ⟨S\X,?_,?_,?_⟩
  · intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp (subV (mem_sdiff.mp hz).1)
    have bound := Nat.mul_le_mul_right w a.1.isLt
    rw [Nat.succ_mul] at bound
    exact mem_range.mpr (show a.1.val*w+a.2.val<J*w by have := ltcell a.2; omega)
  · intro a d tested hit
    have hh (j : ℕ) (hj : j<k) := (mem_sdiff.mp (hit j hj)).1
    rcases mem_union.mp tested with localStep|farStep
    · have dH := mem_range.mp localStep
      let q (j : ℕ) := which (a+j*d)
      have ev (j : ℕ) (hj : j<k) : (q j).1.val*w+(q j).2.val=a+j*d := get _ (subV (hh j hj))
      have constant (j : ℕ) (hj : j<k) : (q j).1=(q 0).1 := by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [←ih (by omega)]
          apply Fin.ext
          have prev := ev j (by omega)
          have nxt := ev (j+1) hj
          rw [Nat.succ_mul] at nxt
          rcases lt_trichotomy (q (j+1)).1.val (q j).1.val with l|e|l
          · have := gap l; have := ltcell (q (j+1)).2; omega
          · exact e
          · have := gap l; have := ZMod.val_lt (q j).2; dsimp [w] at *; omega
      apply small ((q 0).2+φ (q 0).1) d (by omega)
      intro j hj
      have b := has _ (hh j hj)
      change (q j).2+φ (q j).1∈B at b
      rw [constant j hj] at b
      have last := ev j hj
      rw [constant j hj] at last
      have first := ev 0 hk
      simp only [Nat.zero_mul,Nat.add_zero] at first
      have pos : (q j).2.val=(q 0).2.val+j*d := by omega
      have mod := congrArg (fun y : ℕ => (y:ZMod n)) pos
      simp only [Nat.cast_add,ZMod.natCast_zmod_val] at mod
      rw [mod] at b
      convert b using 1; abel
    · have first : a∈S\X := by simpa using hit 0 hk
      have pair : (a,d)∈E := mem_filter.mpr ⟨mem_product.mpr ⟨subV (mem_sdiff.mp first).1,farStep⟩,
        fun j hj => subV (hh j hj)⟩
      have doomed : (a,d)∈bad := mem_filter.mpr ⟨pair,fun j => has _ (hh j j.isLt)⟩
      exact ((mem_sdiff.mp first).2 (mem_image.mpr ⟨(a,d),doomed,rfl⟩)).elim
  · have bsize : E.card≤J*n*D.card := (card_le_card (filter_subset _ _)).trans_eq (by rw [card_product,vsize])
    have lost := card_sdiff_add_card_inter S X
    have below : (S∩X).card≤bad.card := (card_le_card inter_subset_right).trans card_image_le
    rw [sc] at lost
    have cnt : J*B.card-(S\X).card≤bad.card := by omega
    exact (Nat.mul_le_mul_left (n^k) cnt).trans (cheap.trans (Nat.mul_le_mul_right _ bsize))

/-- An unrestricted cap of width L gives a cyclic word of width L+H
and hence the stated exact bound for arbitrary far directions. -/
theorem far_blocks {k L : ℕ} (hk : 0<k) (hL : 0<L) (H J : ℕ) (D : Finset ℕ)
    (far : ∀d∈D, L+H≤d) :
    ∃ A⊆range (J*((L+H)+H)), FreeAt k (range (H+1) ∪ D) A ∧
      (L+H)^k*(J*r k L-A.card)≤J*(L+H)*D.card*(r k L)^k := by
  obtain ⟨A,sa,free,sz⟩ := r_spec hk L
  obtain ⟨B,cyc,bc⟩ := repeat_word (D:=H) (by omega) sa (fun a d _ hit => free a d hit)
  simpa only [bc,sz] using cyclic_blocks hk (by omega) H J B cyc D far

/-- The relative loss for far directions is at most their number times the
(k−1)-st power of the local cyclic density. -/
theorem far_relative {k L : ℕ} (hk : 0<k) (hL : 0<L) (H J : ℕ) (D : Finset ℕ)
    (far : ∀d∈D, L+H≤d) :
    ∃ A⊆range (J*((L+H)+H)), FreeAt k (range (H+1) ∪ D) A ∧
      (1-D.card*((r k L:ℝ)/(L+H:ℕ))^(k-1))*(J:ℝ)*r k L ≤ A.card := by
  obtain ⟨A,sub,free,cost⟩ := far_blocks hk hL H J D far
  refine ⟨A,sub,free,?_⟩
  let n := L+H
  let R := r k L
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by dsimp [n]; omega)
  have theCost : (n:ℝ)^k*((J:ℝ)*R-A.card) ≤ (J:ℝ)*n*D.card*(R:ℝ)^k := by
    by_cases large : A.card≤J*R
    · change n^k*(J*R-A.card)≤J*n*D.card*R^k at cost
      have cc : ((n^k*(J*R-A.card):ℕ):ℝ)≤((J*n*D.card*R^k:ℕ):ℝ) := by exact_mod_cast cost
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub large] using cc
    · have e : (J:ℝ)*R≤A.card := by exact_mod_cast Nat.le_of_not_ge large
      exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg np.le _) (sub_nonpos.mpr e)).trans (by positivity)
  have factor : ((J:ℝ)*n*D.card*(R:ℝ)^k)/(n:ℝ)^k =
      (J:ℝ)*R*(D.card*((R:ℝ)/n)^(k-1)) := by
    rcases k with _|k
    · omega
    · simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,pow_succ,div_pow]
      field_simp
  have rel : (J:ℝ)*R-A.card≤((J:ℝ)*n*D.card*(R:ℝ)^k)/(n:ℝ)^k := by
    apply (le_div_iff₀ (pow_pos np k)).mpr
    rw [mul_comm ((J:ℝ)*R-A.card)]
    exact theCost
  rw [factor] at rel
  change (1-D.card*((R:ℝ)/n)^(k-1))*(J:ℝ)*R≤A.card
  nlinarith only [rel]

open Filter
open scoped Topology

/-- Along arbitrary interval lengths, a guarded tiling covering asymptotically
all sites retains the unrestricted density of its component caps whenever
`|D| * density^(k−1)` tends to zero. -/
theorem far_density {k : ℕ} (hk : 0<k) (N L H J : ℕ→ℕ) (D : ℕ→Finset ℕ)
    (positive : ∀i, 0<L i ∧ 0<N i)
    (fit : ∀i, J i*((L i+H i)+H i)≤N i) (far : ∀i, ∀d∈D i, L i+H i≤d)
    (coverage : Tendsto (fun i => (J i:ℝ)*L i/N i) atTop (𝓝 1))
    (sparse : Tendsto (fun i => ((D i).card:ℝ)*((r k (L i):ℝ)/(L i+H i:ℕ))^(k-1)) atTop (𝓝 0))
    (ε : ℝ) (he : 0<ε) : ∀ᶠ i : ℕ in atTop, ∃ A⊆range (N i),
      FreeAt k (range (H i+1)∪D i) A ∧ (1-ε)*((r k (L i):ℝ)/(L i))≤(A.card:ℝ)/(N i) := by
  have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have conv := (one.sub sparse).mul coverage
  have event := conv.eventually_const_lt (show 1-ε<(1-0)*1 by linarith)
  filter_upwards [event] with i almost
  obtain ⟨A,sub,free,low⟩ := far_relative hk (positive i).1 (H i) (J i) (D i) (far i)
  refine ⟨A,sub.trans (range_mono (fit i)),free,?_⟩
  have nn : (0:ℝ)<N i := by exact_mod_cast (positive i).2
  have ll : (0:ℝ)<L i := by exact_mod_cast (positive i).1
  let q := ((D i).card:ℝ)*((r k (L i):ℝ)/(L i+H i:ℕ))^(k-1)
  change 1-ε < (1-q)*((J i:ℝ)*L i/N i) at almost
  calc _ ≤ (1-q)*((J i:ℝ)*L i/N i)*((r k (L i):ℝ)/L i) :=
              mul_le_mul_of_nonneg_right almost.le (by positivity)
       _ = ((1-q)*(J i:ℝ)*r k (L i))/N i := by field_simp
       _ ≤ _ := div_le_div_of_nonneg_right low nn.le

end Erdos142DirectionPhases
