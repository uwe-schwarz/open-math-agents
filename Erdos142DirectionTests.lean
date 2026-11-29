import Erdos142DigitLines
import Erdos142PeriodicDensity

/-! How much a prescribed list of common differences can enforce.
Four times the step budget, independently of the magnitudes, suffices
in the denominator of the universal lower bound. -/
namespace Erdos142DirectionTests
open Finset Erdos142General
open scoped Classical

/-- Exclude only progressions with a common difference from the list. -/
def FreeAt (k : ℕ) (D A : Finset ℕ) : Prop :=
  ∀ a d : ℕ, d∈D → (∀ j<k, a+j*d∈A) → d=0

private def short (P t : ℕ) : Finset (ZMod P) :=
  ((range t).image (fun z : ℕ => (z:ZMod P))) ∪ ((range t).image (fun z : ℕ => -(z:ZMod P)))

private def code (t : ℕ) (v : ℕ×ℕ) := 2*t*v.1+v.2

private def mask (P t : ℕ) (S : Finset ℕ) : Finset (ZMod P) :=
  (S ×ˢ range t).image (fun v => ((code t v:ℕ):ZMod P))

private lemma code_bound {m t : ℕ} {S : Finset ℕ} (fit : S⊆range m)
    {v : ℕ×ℕ} (hv : v∈S ×ˢ range t) : code t v<2*t*m := by
  obtain ⟨hs,ht⟩ := mem_product.mp hv
  have := Nat.mul_le_mul_left (2*t) (show v.1+1≤m from mem_range.mp (fit hs))
  have := mem_range.mp ht
  dsimp [code]
  rw [Nat.mul_add_one] at *
  omega

private lemma mask_card {m t P : ℕ} [NeZero P] {S : Finset ℕ} (ht : 0<t)
    (fit : S⊆range m) (width : 4*m*t≤P) : (mask P t S).card=S.card*t := by
  have inject : Set.InjOn (fun v : ℕ×ℕ => ((code t v:ℕ):ZMod P)) (↑(S ×ˢ range t)) := by
    intro v hv w hw e
    have low (z : ℕ×ℕ) (hz : z∈S ×ˢ range t) : code t z<P := by
      have := code_bound fit hz
      nlinarith
    have eqn := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (low v hv),ZMod.val_natCast_of_lt (low w hw)] at eqn
    have vl := mem_range.mp (mem_product.mp hv).2
    have wl := mem_range.mp (mem_product.mp hw).2
    have first := congrArg (·/(2*t)) eqn
    simp only [code,Nat.mul_add_div (by omega : 0<2*t),
      Nat.div_eq_of_lt (show v.2<2*t by omega),Nat.div_eq_of_lt (show w.2<2*t by omega),add_zero] at first
    have second : v.2=w.2 := by simpa [code,first] using eqn
    exact Prod.ext first second
  simp only [mask,card_image_of_injOn inject,card_product,card_range]

private lemma step_short {k m t P : ℕ} [NeZero P] (hk : 3≤k) (ht : 0<t)
    {S : Finset ℕ} (free : APFree k S) (fit : S⊆range m) (width : 4*m*t≤P)
    (a d : ZMod P) (hit : ∀ j<k, a+(j:ZMod P)*d∈mask P t S) : d∈short P t := by
  classical
  have pick (j : ℕ) : ∃ v : ℕ×ℕ, j<k →
      v∈S ×ˢ range t ∧ ((code t v:ℕ):ZMod P)=a+(j:ZMod P)*d := by
    by_cases h : j<k
    · obtain ⟨v,hv,e⟩ := mem_image.mp (hit j h)
      exact ⟨v,fun _ => ⟨hv,e⟩⟩
    · exact ⟨(0,0),fun z => (h z).elim⟩
  choose v hv using pick
  let b j := (v j).1
  let e j := (v j).2
  have bh j (h : j<k) : b j∈S := (mem_product.mp (hv j h).1).1
  have eh j (h : j<k) : e j<t := mem_range.mp (mem_product.mp (hv j h).1).2
  have mid (j : ℕ) (hj : j+2<k) : b j+b (j+2)=2*b (j+1) := by
    have field : (↑(code t (v j)+code t (v (j+2)) : ℕ):ZMod P)=
        (↑(code t (v (j+1))+code t (v (j+1)) : ℕ):ZMod P) := by
      rw [Nat.cast_add,Nat.cast_add,(hv j (by omega)).2,(hv (j+2) hj).2,(hv (j+1) (by omega)).2]
      push_cast
      ring
    have bound (i : ℕ) (hi : i<k) := code_bound fit (hv i hi).1
    have raw := congrArg ZMod.val field
    rw [ZMod.val_natCast_of_lt (by nlinarith [bound j (by omega),bound (j+2) hj]),
      ZMod.val_natCast_of_lt (by nlinarith [bound (j+1) (by omega)])] at raw
    have regroup : 2*t*(b j+b (j+2))+(e j+e (j+2)) =
        2*t*(2*b (j+1))+(e (j+1)+e (j+1)) := by
      change 2*t*b j+e j+(2*t*b (j+2)+e (j+2)) =
        2*t*b (j+1)+e (j+1)+(2*t*b (j+1)+e (j+1)) at raw
      nlinarith only [raw]
    have lj := eh j (by omega)
    have lk := eh (j+1) (by omega)
    have ll := eh (j+2) hj
    have h := congrArg (·/(2*t)) regroup
    simpa only [Nat.mul_add_div (by omega : 0<2*t),Nat.div_eq_of_lt (show e j+e (j+2)<2*t by omega),
      Nat.div_eq_of_lt (show e (j+1)+e (j+1)<2*t by omega),add_zero] using h
  let s := (b 1 : ℤ)-(b 0:ℤ)
  have form (j : ℕ) (hj : j<k) : (b j:ℤ)=(b 0:ℤ)+(j:ℤ)*s := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _|j
      · simp
      rcases j with _|j
      · simp [s]
      have tmid : (b j:ℤ)+(b (j+2):ℤ)=2*(b (j+1):ℤ) := by exact_mod_cast mid j hj
      rw [ih j (by omega) (by omega),ih (j+1) (by omega) (by omega)] at tmid
      push_cast at tmid ⊢
      linarith
  have same : b 0=b 1 := by
    by_contra ne
    have nz : s≠0 := by dsimp [s]; omega
    have cap := Erdos142DigitLines.affine_free (I:=range k) (by omega) free b s (b 0) nz
      (fun j hj => ⟨bh j (mem_range.mp hj),form j (mem_range.mp hj)⟩)
    exact Nat.one_ne_zero (cap 0 1 (by intro j hj; simpa using mem_range.mpr hj))
  have h0 := (hv 0 (by omega)).2
  have h1 := (hv 1 (by omega)).2
  simp only [Nat.cast_zero,zero_mul,add_zero] at h0
  change ((2*t*b 0+e 0:ℕ):ZMod P)=a at h0
  simp only [Nat.cast_one,one_mul] at h1
  change ((2*t*b 1+e 1:ℕ):ZMod P)=a+d at h1
  rw [same] at h0
  push_cast at h0 h1
  have equ : d=(e 1:ZMod P)-(e 0:ZMod P) := by linear_combination h0-h1
  by_cases order : e 0≤e 1
  · exact mem_union_left _ (mem_image.mpr ⟨e 1-e 0,mem_range.mpr (by have := eh 1 (by omega); omega),
      (Nat.cast_sub order).trans equ.symm⟩)
  · apply mem_union_right
    apply mem_image.mpr
    refine ⟨e 0-e 1,mem_range.mpr (by have := eh 0 (by omega); omega),?_⟩
    rw [Nat.cast_sub (by omega : e 1≤e 0),neg_sub,equ]

private lemma choose_multiplier {P N m t : ℕ} [Fact P.Prime] (hn : N≤P) (hm : 0<m) (ht : 0<t)
    (width : 4*m*t≤P) (Q bad : Finset (ZMod P)) (qs : Q.card≤2*t) (bs : bad.card≤m*(2*t)) :
    ∃ u∉bad, ∃ T : Finset ℕ, m*T.card≤N ∧
      ∀ d<N, d≠0 → u*(d:ZMod P)∈Q → d∈T := by
  classical
  let active := (range N).erase 0
  let S (u : ZMod P) := active.filter (fun d : ℕ => u*(d:ZMod P)∈Q)
  have total : (∑u : ZMod P, (S u).card)≤N*(2*t) := calc
    _ = ∑u : ZMod P, ∑d∈active, (if u*(d:ZMod P)∈Q then 1 else 0 : ℕ) := by simp [S]
    _ = ∑d∈active, ∑u : ZMod P, (if u*(d:ZMod P)∈Q then 1 else 0 : ℕ) := sum_comm
    _ = ∑_d∈active, Q.card := by
      apply sum_congr rfl
      intro d hd
      have nz := (mem_erase.mp hd).1
      have ltP := (mem_range.mp (mem_erase.mp hd).2).trans_le hn
      have dn : (d:ZMod P)≠0 := by
        intro e
        have := congrArg ZMod.val e
        simp [ZMod.val_natCast_of_lt ltP,nz] at this
      exact (Equiv.sum_comp (Equiv.mulRight₀ (d:ZMod P) dn) (fun x => if x∈Q then (1:ℕ) else 0)).trans (by simp)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul (by simpa [active] using card_le_card (erase_subset 0 (range N))) qs
  let good := badᶜ
  have count : good.card=P-bad.card := by change badᶜ.card=P-bad.card; rw [card_compl,ZMod.card]
  have both : bad.card+m*(2*t)≤P := by nlinarith only [width,bs]
  have many : m*(2*t)≤good.card := by omega
  have positive := (Nat.mul_pos hm (Nat.mul_pos (by decide : 0<2) ht)).trans_le many
  obtain ⟨u,hu,least⟩ := good.exists_min_image (fun u => (S u).card) (card_pos.mp positive)
  have bound : good.card*(S u).card≤N*(2*t) := calc
    _ = ∑_v∈good, (S u).card := by simp
    _ ≤ ∑v∈good, (S v).card := sum_le_sum least
    _ ≤ ∑v : ZMod P, (S v).card := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ ≤ _ := total
  refine ⟨u,mem_compl.mp hu,S u,?_,fun d hd nz yes => mem_filter.mpr ⟨mem_erase.mpr ⟨nz,mem_range.mpr hd⟩,yes⟩⟩
  apply Nat.le_of_mul_le_mul_left (c:=good.card) _ positive
  nlinarith only [Nat.mul_le_mul_left m bound,Nat.mul_le_mul_left N many]

private lemma short_card (P t : ℕ) : (short P t).card≤2*t := calc
  _ ≤ _ := card_union_le _ _
  _ ≤ t+t := Nat.add_le_add (by simpa using (card_image_le
    (s:=range t) (f:=fun v : ℕ => (v:ZMod P)))) (by simpa using (card_image_le
    (s:=range t) (f:=fun v : ℕ => -(v:ZMod P))))
  _ = _ := by omega

private lemma hash_cap {k m N P : ℕ} [Fact P.Prime] (hk : 3≤k) (hm : 0<m)
    (needed : 4*m*(N*m+1)<P) (u : ZMod P) : ∃ A⊆range N, N*r k m≤4*m*A.card ∧
    ∀ a d : ℕ, (∀j<k, a+j*d∈A) → u*(d:ZMod P)∈short P (P/(4*m)) := by
  classical
  obtain ⟨S,fit,free,cardS⟩ := r_spec (k:=k) (by omega) m
  let t := P/(4*m)
  have cap : r k m≤m := by simpa [cardS] using card_le_card fit
  have per : 0<4*m := by omega
  have four : 4*m≤P := (Nat.le_mul_of_pos_right _ (by omega : 0<N*m+1)).trans needed.le
  have ht : 0<t := Nat.div_pos four per
  have width : 4*m*t≤P := Nat.mul_div_le _ _
  let Q := short P t
  let C := mask P t S
  let A (v : ZMod P) := (range N).filter (fun x : ℕ => u*(x:ZMod P)+v∈C)
  have total : (∑v : ZMod P,(A v).card)=N*C.card := calc
    _ = ∑v : ZMod P,∑x∈range N,(if u*(x:ZMod P)+v∈C then 1 else 0 : ℕ) := by simp [A]
    _ = ∑x∈range N,∑v : ZMod P,(if u*(x:ZMod P)+v∈C then 1 else 0 : ℕ) := sum_comm
    _ = ∑_x∈range N,C.card := by
      apply sum_congr rfl
      intro x _
      exact (Equiv.sum_comp (Equiv.addLeft (u*(x:ZMod P))) (fun v => if v∈C then (1:ℕ) else 0)).trans
        (by simp)
    _ = _ := by simp
  obtain ⟨v,_,hmax⟩ := (univ : Finset (ZMod P)).exists_max_image (fun y => (A y).card) univ_nonempty
  have high : N*(r k m*t)≤P*(A v).card := by
    have hh := sum_le_sum (s:=univ) hmax
    rw [total,show C.card=r k m*t by rw [←cardS]; exact mask_card ht fit width] at hh
    simpa using hh
  have direction {a d : ℕ} (hit : ∀j<k, a+j*d∈A v) : u*(d:ZMod P)∈Q := by
    apply step_short hk ht free fit width (u*a+v) (u*d)
    intro j hj
    have h := (mem_filter.mp (hit j hj)).2
    simp only [Nat.cast_add,Nat.cast_mul] at h
    convert h using 1; ring
  refine ⟨A v,filter_subset _ _,?_,fun _ _ hit => direction hit⟩
  · by_contra! failure
    have guard : 4*m*(N*r k m)<P := (Nat.mul_le_mul_left (4*m)
      ((Nat.mul_le_mul_left N cap).trans (Nat.le_succ _))).trans_lt needed
    have floor := Nat.div_add_mod P (4*m)
    have rem := Nat.mod_lt P per
    change 4*m*t+P%(4*m)=P at floor
    have cost : (N*r k m)*(P%(4*m))<P := (Nat.mul_le_mul_left (N*r k m) rem.le).trans_lt
      (by simpa only [Nat.mul_comm] using guard)
    have floorCost := congrArg (fun z => (N*r k m)*z) floor
    have expanded := Nat.mul_le_mul_left (4*m) high
    have deficit := Nat.mul_le_mul_left P (Nat.succ_le_of_lt failure)
    nlinarith only [cost,floorCost,expanded,deficit]

/-- Avoid m prescribed directions and restrict all remaining positive
progression differences to at most N/m values, without further density loss. -/
theorem avoid_steps_sparse {k m : ℕ} (hk : 3≤k) (hm : 0<m) (D : Finset ℕ) (count : D.card≤m) (N : ℕ) :
    ∃ A⊆range N, ∃ T : Finset ℕ, FreeAt k D A ∧ N*r k m≤4*m*A.card ∧ m*T.card≤N ∧
      ∀ a d : ℕ, d≠0 → (∀j<k, a+j*d∈A) → d∈T := by
  classical
  obtain ⟨P,large,prime⟩ := Nat.exists_infinite_primes (D.sup id+4*m*(N*m+1)+1)
  let _ : Fact P.Prime := ⟨prime⟩
  let t := P/(4*m)
  have needed : 4*m*(N*m+1)<P := by omega
  have per : 0<4*m := by omega
  have four : 4*m≤P := (Nat.le_mul_of_pos_right _ (by omega : 0<N*m+1)).trans needed.le
  have ht : 0<t := Nat.div_pos four per
  have width : 4*m*t≤P := Nat.mul_div_le _ _
  let Q := short P t
  let bad := (D.erase 0).biUnion (fun d : ℕ => Q.image (fun w => w/(d:ZMod P)))
  have qs : Q.card≤2*t := short_card _ _
  have few : bad.card≤m*(2*t) := calc
    _ ≤ ∑d∈D.erase 0, (Q.image (fun w => w/(d:ZMod P))).card := card_biUnion_le
    _ ≤ ∑_d∈D.erase 0, Q.card := sum_le_sum (fun _ _ => card_image_le)
    _ = (D.erase 0).card*Q.card := by simp
    _ ≤ m*(2*t) := Nat.mul_le_mul ((card_le_card (erase_subset ..)).trans count) qs
  have above : N≤P := by
    have first := Nat.le_mul_of_pos_right N hm
    have again := Nat.le_mul_of_pos_left (N*m+1) per
    omega
  obtain ⟨u,hu,T,smallT,inside⟩ := choose_multiplier above hm ht width Q bad qs few
  have separated {d : ℕ} (hd : d∈D) (nz : d≠0) : u*(d:ZMod P)∉Q := by
    intro yes
    have small : d<P := by have := le_sup (f:=id) hd; change d≤D.sup id at this; omega
    have dne : (d:ZMod P)≠0 := by
      intro e
      have := congrArg ZMod.val e
      simp [ZMod.val_natCast_of_lt small,nz] at this
    exact hu (mem_biUnion.mpr ⟨d,mem_erase.mpr ⟨nz,hd⟩,
      mem_image.mpr ⟨_,yes,mul_div_cancel_right₀ u dne⟩⟩)
  obtain ⟨A,sa,size,hitdir⟩ := hash_cap hk hm needed u
  refine ⟨A,sa,T,?_,size,smallT,?_⟩
  · intro a d hd hit
    by_contra ne
    exact separated hd ne (hitdir a d hit)
  · intro a d ne hit
    have bd := mem_range.mp (sa (hit 1 (by omega)))
    simp only [one_mul] at bd
    exact inside d (by omega) ne (hitdir a d hit)

/-- For any m designated differences one can avoid them all while keeping
at least r(k,m)/(4m) of any interval, uniformly in the sizes of the differences. -/
theorem avoid_steps {k m : ℕ} (hk : 3≤k) (hm : 0<m) (D : Finset ℕ) (count : D.card≤m) (N : ℕ) :
    ∃ A⊆range N, FreeAt k D A ∧ N*r k m≤4*m*A.card := by
  obtain ⟨A,fit,_,free,size,_⟩ := avoid_steps_sparse hk hm D count N
  exact ⟨A,fit,free,size⟩

/-- A finite distribution on large sets such that each positive direction
is a witness on at most 1/(2m) of the samples. -/
theorem hard_distribution {k m : ℕ} (hk : 3≤k) (hm : 0<m) (N : ℕ) :
    ∃ P : ℕ, 0<P ∧ ∃ F : Fin P→Finset ℕ,
      (∀u, F u⊆range N ∧ N*r k m≤4*m*(F u).card) ∧
      ∀ d : ℕ, 2*m*((univ : Finset (Fin P)).filter (fun u => ¬FreeAt k {d} (F u))).card≤P := by
  classical
  obtain ⟨P,large,prime⟩ := Nat.exists_infinite_primes (4*m*(N*m+1)+N+1)
  let _ : Fact P.Prime := ⟨prime⟩
  have needed : 4*m*(N*m+1)<P := by omega
  let t := P/(4*m)
  let E := (ZMod.finEquiv P).toEquiv
  choose F sub size dir using fun u : Fin P => hash_cap hk hm needed (E u)
  refine ⟨P,prime.pos,F,fun u => ⟨sub u,size u⟩,?_⟩
  intro d
  let L := (univ : Finset (Fin P)).filter (fun u => ¬FreeAt k {d} (F u))
  have bad (u : Fin P) (hu : u∈L) : 0<d ∧ d<N ∧ (E u)*(d:ZMod P)∈short P t := by
    have fail := (mem_filter.mp hu).2
    unfold FreeAt at fail
    push Not at fail
    obtain ⟨a,step,hstep,hit,ne⟩ := fail
    have eql := mem_singleton.mp hstep
    subst step
    have low := mem_range.mp (sub u (hit 1 (by omega)))
    simp only [one_mul] at low
    exact ⟨Nat.pos_of_ne_zero ne,by omega,dir u a d hit⟩
  change 2*m*L.card≤P
  by_cases alive : L.Nonempty
  · obtain ⟨u,hu⟩ := alive
    have hb := bad u hu
    have dn : (d:ZMod P)≠0 := by
      have ltP : d<P := by omega
      intro h
      have := congrArg ZMod.val h
      simp [ZMod.val_natCast_of_lt ltP,hb.1.ne'] at this
    let perm := E.trans (Equiv.mulRight₀ (d:ZMod P) dn)
    have subs : L.image perm⊆short P t := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      exact (bad v hv).2.2
    have count := card_le_card subs
    rw [card_image_of_injective _ perm.injective] at count
    have limit := count.trans (short_card _ _)
    calc _ ≤ 2*m*(2*t) := Nat.mul_le_mul_left _ limit
         _ = 4*m*t := by ring
         _ ≤ P := Nat.mul_div_le _ _
  · simp [not_nonempty_iff_eq_empty.mp alive]

/-- A dilated packet of short differences matches the order of the universal
lower bound. Partition the residue chains modulo s into blocks of length m. -/
theorem packet_upper {k s m N : ℕ} (hk : 3≤k) (hs : 0<s) (hm : 0<m)
    {D A : Finset ℕ} (rules : ∀ d, 0<d → d<m → s*d∈D)
    (fit : A⊆range N) (free : FreeAt k D A) :
    A.card≤(N/(s*m)+1)*s*r k m := by
  classical
  let coordinate (x : ℕ) := (x/s/m,x%s)
  let packet (p : ℕ×ℕ) := (range m).filter (fun z : ℕ => s*(p.1*m+z)+p.2∈A)
  have back (x : ℕ) : s*((x/s/m)*m+(x/s)%m)+x%s=x := by
    rw [Nat.mul_comm (x/s/m) m,Nat.div_add_mod,Nat.div_add_mod]
  have localCap (p : ℕ×ℕ) : (packet p).card≤r k m := by
    apply le_r (filter_subset _ _)
    intro a d hit
    by_contra nz
    have one := mem_range.mp (mem_filter.mp (hit 1 (by omega))).1
    simp only [one_mul] at one
    have pow := free (s*(p.1*m+a)+p.2) (s*d) (rules d (by omega) (by omega)) (fun j hj => by
      have e := (mem_filter.mp (hit j hj)).2
      convert e using 1; ring)
    exact (Nat.mul_ne_zero hs.ne' nz) pow
  let idx := range (N/(s*m)+1) ×ˢ range s
  have inside {x} (hx : x∈A) : coordinate x∈idx := by
    have lo := (mem_range.mp (fit hx)).le
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr (Nat.mod_lt _ hs)⟩
    dsimp [coordinate]
    rw [Nat.div_div_eq_div_mul]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right lo)
  have fibers (p : ℕ×ℕ) (_hp : p∈idx) : (A.filter (fun x => coordinate x=p)).card ≤ r k m := by
    let g (x : ℕ) := (x/s)%m
    have recover {x : ℕ} (hx : x∈A.filter (fun x => coordinate x=p)) :
        s*(p.1*m+g x)+p.2=x := by
      rw [←(mem_filter.mp hx).2]
      exact back x
    have sub : (A.filter (fun x => coordinate x=p)).image g ⊆ packet p := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),(recover hx).symm ▸ (mem_filter.mp hx).1⟩
    have inj : Set.InjOn g (↑(A.filter (fun x => coordinate x=p))) := by
      intro x hx y hy eq
      rw [←recover hx,eq,recover hy]
    have h := card_le_card sub
    rw [card_image_of_injOn inj] at h
    exact h.trans (localCap p)
  have bound := card_le_mul_card_image_of_maps_to (s:=A) (t:=idx) (f:=coordinate)
    (fun _ => inside) (r k m) fibers
  change A.card≤((N/(s*m)+1)*s)*r k m
  rw [Nat.mul_comm ((N/(s*m)+1)*s)]
  simpa only [idx,card_product,card_range] using bound

/-- The first m positive differences suffice, with an additive final block. -/
theorem consecutive_upper {k m N : ℕ} (hk : 3≤k) (hm : 0<m)
    {A : Finset ℕ} (fit : A⊆range N) (free : FreeAt k (Icc 1 m) A) :
    A.card≤(N/m+1)*r k m := by
  simpa only [one_mul,mul_one] using packet_upper (s:=1) hk (by decide) hm
    (fun d hd hm => mem_Icc.mpr ⟨by omega,by simpa using hm.le⟩) fit free

end Erdos142DirectionTests
