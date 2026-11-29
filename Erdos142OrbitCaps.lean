import Erdos142FoldTransfer
import Erdos142CoprimeBoxes
import Erdos142PeriodicDensity

/-! Finite cyclic progression-free sets exactly invariant under doubling. -/

namespace Erdos142General.OrbitCaps

open Finset Erdos142General.Folds

/-- Distinct powers of two in one period must have distinct tags; their modular
midpoint relations must identify the three indices. -/
def Separates (w m : ℕ) : Prop := ∀ a<m, ∀ b<m, ∀ c<m,
  (2:ZMod w)^a + 2^c = 2^b+2^b → a=b ∧ c=b

private theorem free_of_slices {ι : Type*} {k p w : ℕ} (hk : 3≤k)
    (e : ZMod (p*w) ≃+* ZMod p × ZMod w) (T : ι → Prop)
    (loTag : ι → ZMod p) (hiTag : ι → ZMod w) (un : ∀ i, T i → IsUnit (loTag i))
    (tag : ∀ i, T i → ∀ j, T j → ∀ l, T l →
      hiTag i+hiTag l=hiTag j+hiTag j → i=j ∧ l=j)
    {S : Finset (ZMod p)} (free : Free k S) {A : Finset (ZMod (p*w))}
    (mem : ∀ {z}, z∈A → ∃ i, T i ∧ ∃ s∈S,
      (e z).1=loTag i*s ∧ (e z).2=hiTag i) : Free k A := by
  classical
  have taginj {i j} (hi : T i) (hj : T j) (eq : hiTag i=hiTag j) : i=j :=
    (tag i hi j hj i hi (by rw [eq])).1
  intro a d terms
  choose I bound x member first second using fun i : Fin k => mem (terms i.val i.isLt)
  let i₀ : Fin k := ⟨0,by omega⟩
  let i₁ : Fin k := ⟨1,by omega⟩
  let i₂ : Fin k := ⟨2,by omega⟩
  have line : (e a).2+(e (a+2*d)).2=(e (a+d)).2+(e (a+d)).2 := by
    have alt : a+(a+2*d)=(a+d)+(a+d) := by ring
    simpa only [map_add,Prod.snd_add] using congrArg (fun z => (e z).2) alt
  have y0 : (e a).2=hiTag (I i₀) := by simpa [i₀] using second i₀
  have y1 : (e (a+d)).2=hiTag (I i₁) := by simpa [i₁] using second i₁
  have y2 : (e (a+2*d)).2=hiTag (I i₂) := by simpa [i₂] using second i₂
  have ij := tag _ (bound i₀) _ (bound i₁) _ (bound i₂) (by simpa only [← y0,← y1,← y2] using line)
  have dz : (e d).2=0 := by
    have eq : (e a).2=(e (a+d)).2 := y0.trans ((congrArg hiTag ij.1).trans y1.symm)
    simp only [map_add,Prod.snd_add] at eq
    linear_combination -eq
  have iy (i : Fin k) : I i=I i₀ := by
    apply taginj (bound i) (bound i₀)
    rw [← second,← y0]
    simp [dz]
  let u := (un _ (bound i₀)).unit
  have hu : (u:ZMod p)=loTag (I i₀) := (un _ (bound i₀)).unit_spec
  have left : (↑u⁻¹:ZMod p)*(e d).1=0 := by
    apply free ((↑u⁻¹:ZMod p)*(e a).1) ((↑u⁻¹:ZMod p)*(e d).1)
    intro i hi
    let j : Fin k := ⟨i,hi⟩
    have eq := first j
    rw [iy,← hu] at eq
    have recover := congrArg (fun z : ZMod p => (↑u⁻¹:ZMod p)*z) eq
    simp only [map_add,map_mul,map_natCast,Prod.fst_add,Prod.fst_mul,
      Prod.fst_natCast,← mul_assoc,Units.inv_mul,one_mul] at recover
    have out : (↑u⁻¹:ZMod p)*(e a).1+(i:ZMod p)*((↑u⁻¹:ZMod p)*(e d).1)=x j := by
      rw [← recover]
      dsimp only [j]
      ring
    rw [out]
    exact member j
  apply e.injective
  apply Prod.ext
  · have eq := congrArg (fun z : ZMod p => (u:ZMod p)*z) left
    simpa [← mul_assoc] using eq
  · simpa using dz

/-- A progression-free fiber can be transported round a full orbit with
exactly one copy per tag, when doubling closes in both moduli. -/
theorem orbit_lift {m k p w : ℕ} (hm : 0<m) (hk : 3≤k) (cop : p.Coprime w)
    (low : (2:ZMod p)^m=1) (high : (2:ZMod w)^m=1) (tag : Separates w m)
    (S : Finset (ZMod p)) (free : Free k S) :
    ∃ A : Finset (ZMod (p*w)), Free k A ∧ A.image (fun x => 2*x)=A ∧ A.card=m*S.card := by
  classical
  let e := ZMod.chineseRemainder cop
  let pack (u : ℕ × ZMod p) := e.symm ((2:ZMod p)^u.1*u.2,(2:ZMod w)^u.1)
  let A := ((range m) ×ˢ S).image pack
  have un : IsUnit (2:ZMod p) := (isUnit_pow_iff hm.ne').mp (by rw [low]; exact isUnit_one)
  have taginj {i j : ℕ} (hi : i<m) (hj : j<m) (eq : (2:ZMod w)^i=2^j) : i=j :=
    (tag i hi j hj i hi (by rw [eq])).1
  have inj : Set.InjOn pack (((range m) ×ˢ S : Finset (ℕ × ZMod p)) : Set (ℕ × ZMod p)) := by
    rintro ⟨i,x⟩ hi ⟨j,y⟩ hj eq
    have H := e.symm.injective eq
    have tagEq := congrArg Prod.snd H
    have ij := taginj (mem_range.mp (mem_product.mp hi).1) (mem_range.mp (mem_product.mp hj).1) tagEq
    change i=j at ij
    subst j
    exact Prod.ext rfl ((un.pow i).mul_right_inj.mp (congrArg Prod.fst H))
  have mem {z : ZMod (p*w)} (hz : z∈A) : ∃ i<m, ∃ s∈S,
      (e z).1=(2:ZMod p)^i*s ∧ (e z).2=(2:ZMod w)^i := by
    obtain ⟨⟨i,s⟩,h,rfl⟩ := mem_image.mp hz
    exact ⟨i,mem_range.mp (mem_product.mp h).1,s,(mem_product.mp h).2,
      by simp [pack],by simp [pack]⟩
  have size : A.card=m*S.card := by
    dsimp only [A]
    rw [card_image_of_injOn inj,card_product,card_range]
  refine ⟨A,?_,?_,size⟩
  · exact free_of_slices hk e (·<m) (fun i => (2:ZMod p)^i)
      (fun i => (2:ZMod w)^i) (fun i _ => un.pow i) tag free mem
  · have stable {z : ZMod (p*w)} (hz : z∈A) : 2*z∈A := by
      obtain ⟨i,hi,s,hs,l,r⟩ := mem hz
      let j := if i+1=m then 0 else i+1
      have jl : j<m := by dsimp [j]; split <;> omega
      have lp : (2:ZMod p)^j=2*2^i := by
        dsimp [j]; split_ifs with h
        · simpa only [pow_zero,← pow_succ',h] using low.symm
        · rw [pow_succ']
      have rp : (2:ZMod w)^j=2*2^i := by
        dsimp [j]; split_ifs with h
        · simpa only [pow_zero,← pow_succ',h] using high.symm
        · rw [pow_succ']
      apply mem_image.mpr
      refine ⟨(j,s),mem_product.mpr ⟨mem_range.mpr jl,hs⟩,?_⟩
      apply e.injective
      change e (e.symm _) = _
      rw [e.apply_symm_apply]
      ext <;> simp [map_ofNat,lp,rp,l,r,mul_assoc]
    have inc : A.image (fun x => 2*x) ⊆ A := by
      intro _ h; obtain ⟨z,hz,rfl⟩ := mem_image.mp h; exact stable hz
    have unitHigh : IsUnit (2:ZMod w) := (isUnit_pow_iff hm.ne').mp (by rw [high]; exact isUnit_one)
    have inj2 : Function.Injective (fun x : ZMod (p*w) => 2*x) := by
      intro x y he
      have he' := congrArg e he
      simp only [map_mul,map_ofNat] at he'
      apply e.injective
      apply Prod.ext
      · exact un.mul_right_inj.mp (congrArg Prod.fst he')
      · exact unitHigh.mul_right_inj.mp (congrArg Prod.snd he')
    exact eq_of_subset_of_card_le inc (by rw [card_image_of_injective _ inj2])

/-- Doubling closes after d steps in the Mersenne modulus. -/
theorem mersenne_period {d : ℕ} (_hd : 0<d) : (2:ZMod (2^d-1))^d=1 := by
  have hp : 0<(2:ℕ)^d := pow_pos (by decide) _
  have eq : 2^d=(2^d-1)+1 := by omega
  calc
    _ = (((2:ℕ)^d:ℕ):ZMod (2^d-1)) := by norm_cast
    _ = _ := by
      have hc := congrArg (fun n : ℕ => (n:ZMod (2^d-1))) eq
      simpa only [Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add] using hc

/-- A single one-bit digit cannot be the sum of two different one-bit digits
modulo a Mersenne number, which separates one full orbit. -/
theorem mersenne_separates {d : ℕ} (hd : 2≤d) : Separates (2^d-1) d := by
  let Q := 2^d-1
  have v4 : (4:ℕ)≤2^d := Nat.pow_le_pow_right (by decide : 0<2) hd
  have small {i : ℕ} (hi : i<d) : 2^i<Q := by
    have hle := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤d by omega)
    rw [pow_succ'] at hle
    dsimp [Q]
    by_cases hz : i=0
    · subst i; simp; omega
    · have e2 := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ i by omega)
      simp only [pow_one] at e2
      omega
  have not_sum {a c t : ℕ} (hac : a<c) (hc : c<d) (ht : t<d) :
      (2:ZMod Q)^a+2^c≠2^t := by
    intro h
    have hh : ((2^a+2^c:ℕ):ZMod Q)=((2^t:ℕ):ZMod Q) := by simpa using h
    have he := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hh
    rw [Nat.mod_eq_of_lt (small ht)] at he
    have ac := Nat.pow_lt_pow_right (by decide : 1<2) hac
    have cd := Nat.pow_le_pow_right (by decide : 0<2) (show c+1≤d by omega)
    rw [pow_succ'] at cd
    have qle : 2^a+2^c≤Q := by dsimp [Q]; omega
    have pos : 0<(2:ℕ)^t := pow_pos (by decide) _
    have slt : 2^a+2^c<Q := lt_of_le_of_ne qle (fun eq => by rw [eq,Nat.mod_self] at he; omega)
    rw [Nat.mod_eq_of_lt slt] at he
    by_cases low : t≤c
    · have vl := Nat.pow_le_pow_right (by decide : 0<2) low
      have := pow_pos (by decide : 0<(2:ℕ)) a
      omega
    · have vh := Nat.pow_le_pow_right (by decide : 0<2) (show c+1≤t by omega)
      rw [pow_succ'] at vh
      omega
  have period := mersenne_period (by omega : 0<d)
  have unit : IsUnit (2:ZMod Q) := (isUnit_pow_iff (by omega : d≠0)).mp (by rw [period]; exact isUnit_one)
  intro a ha b hb c hc rel
  obtain ⟨t,ht,rep⟩ : ∃ t<d, (2:ZMod Q)^b+2^b=2^t := by
    by_cases last : b+1=d
    · exact ⟨0,by omega,by rw [← two_mul,← pow_succ',last,period,pow_zero]⟩
    · exact ⟨b+1,by omega,by rw [pow_succ',two_mul]⟩
  change (2:ZMod Q)^a+2^c=(2:ZMod Q)^b+2^b at rel
  have ac : a=c := by
    rcases lt_trichotomy a c with lo|eq|up
    · exact (not_sum lo hc ht (rel.trans rep)).elim
    · exact eq
    · exact (not_sum up ha ht ((add_comm _ _).trans (rel.trans rep))).elim
  subst c
  rw [← two_mul,← two_mul] at rel
  have heq := unit.mul_right_inj.mp rel
  have nn : ((2^a:ℕ):ZMod Q)=((2^b:ℕ):ZMod Q) := by simpa using heq
  have val := (ZMod.natCast_eq_natCast_iff' _ _ _).mp nn
  rw [Nat.mod_eq_of_lt (small ha),Nat.mod_eq_of_lt (small hb)] at val
  have eq := (Nat.pow_right_injective (by decide : 1<2)) val
  exact ⟨eq,eq⟩

/-- Lifting to a tag modulus containing the constituent Mersenne numbers
separates the index modulo each of the pairwise coprime exponents. -/
theorem composite_separates {h W : ℕ} (d : Fin h → ℕ)
    (hd : ∀ i, 2≤d i) (cop : Pairwise (fun i j => (d i).Coprime (d j)))
    (divides : ∀ i, 2^(d i)-1∣W) : Separates W (∏ i,d i) := by
  intro a ha b hb c hc eq
  have each (i : Fin h) : a%d i=b%d i ∧ c%d i=b%d i := by
    let U := 2^(d i)-1
    let red := ZMod.castHom (divides i) (ZMod U)
    have mapped := congrArg red eq
    simp only [map_add,map_pow,map_ofNat] at mapped
    have period : (2:ZMod U)^(d i)=1 := mersenne_period (by have := hd i; omega)
    have reduce (n : ℕ) : (2:ZMod U)^n=(2:ZMod U)^(n%d i) := by
      conv_lhs => rw [← Nat.mod_add_div n (d i),pow_add,pow_mul,period,one_pow,mul_one]
    apply mersenne_separates (hd i) _ (Nat.mod_lt _ (by have := hd i; omega))
      _ (Nat.mod_lt _ (by have := hd i; omega)) _ (Nat.mod_lt _ (by have := hd i; omega))
    simpa only [← reduce a,← reduce b,← reduce c] using mapped
  let E := Erdos142CoprimeBoxes.residueEquiv d (fun i => by have := hd i; omega) cop
  have recover {x y : ℕ} (hx : x<∏ i,d i) (hy : y<∏ i,d i) (hm : ∀ i, x%d i=y%d i) : x=y := by
    have f : E ⟨x,hx⟩=E ⟨y,hy⟩ := by
      funext i
      apply Fin.ext
      simpa [E,Erdos142CoprimeBoxes.residueEquiv_apply] using hm i
    exact congrArg Fin.val (E.injective f)
  exact ⟨recover ha hb (fun i => (each i).1),recover hc hb (fun i => (each i).2)⟩

/-- A cyclic group contains an integer extremizer on its initial half interval.
Either orientation of a cyclic progression has step at most the complementary gap. -/
theorem interval_fiber {k p : ℕ} (hk : 0<k) (hp : 0<p) :
    ∃ S : Finset (ZMod p), Free k S ∧ S.card=r k (p/2) := by
  let _ : NeZero p := ⟨hp.ne'⟩
  obtain ⟨S,hs,hf,hc⟩ := r_spec hk (p/2)
  have eqp : p/2+(p-p/2)=p := by omega
  have available := Periodic.repeat_word (D := p-p/2) (by omega : 0<p/2+(p-p/2)) hs
    (fun a d _ terms => hf a d terms)
  rw [eqp] at available
  obtain ⟨A,hA,hcard⟩ := available
  refine ⟨A,?_,hcard.trans hc⟩
  have forward (a d : ZMod p) (small : d.val≤p-p/2)
      (terms : ∀ i<k, a+(i:ZMod p)*d∈A) : d=0 := by
    have zv := hA a d.val small (fun i hi => by
      simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using terms i hi)
    exact ZMod.val_injective _ (by simpa only [ZMod.val_zero] using zv)
  intro a d terms
  by_cases small : d.val≤p-p/2
  · exact forward a d small terms
  · have nsmall : (-d).val≤p-p/2 := by rw [ZMod.neg_val]; split <;> omega
    apply neg_eq_zero.mp
    apply forward (a+((k-1:ℕ):ZMod p)*d) (-d) nsmall
    intro i hi
    have heq : (k-1-i:ℕ)+i=k-1 := by omega
    have cast := congrArg (fun z : ℕ => (z:ZMod p)) heq
    push_cast at cast
    rw [← cast]
    convert terms (k-1-i) (by omega) using 1
    ring

/-- Exact doubling invariance and the cardinality of the input integer extremizer
hold simultaneously on the product modulus. -/
theorem orbit_from_interval {m k p w : ℕ} (hm : 0<m) (hk : 3≤k) (hp : 0<p)
    (cop : p.Coprime w) (low : (2:ZMod p)^m=1) (high : (2:ZMod w)^m=1)
    (tag : Separates w m) :
    ∃ A : Finset (ZMod (p*w)), Free k A ∧ A.image (fun x => 2*x)=A ∧
      A.card=m*r k (p/2) := by
  obtain ⟨S,hfree,hcard⟩ := interval_fiber (by omega : 0<k) hp
  simpa only [hcard] using orbit_lift hm hk cop low high tag S hfree

/-- A finite set of integer labels with no mixed midpoint relation modulo the tag
modulus transports an interval extremizer. For every multiplier, only labels
whose successors leave the label set can lose points. -/
theorem packet_from_interval {k p w : ℕ} (hk : 3≤k) (hp : 0<p) (cop : p.Coprime w)
    (T : Finset ℕ) (unit : ∀ t∈T, IsUnit (t:ZMod p))
    (tag : ∀ i∈T, ∀ j∈T, ∀ l∈T, (i:ZMod w)+l=(j:ZMod w)+j → i=j ∧ l=j) :
    ∃ A : Finset (ZMod (p*w)), Free k A ∧ A.card=T.card*r k (p/2) ∧
      ∀ g : ℕ, (A.filter (fun x => (g:ZMod (p*w))*x∉A)).card ≤
        (T.filter (fun t => g*t∉T)).card*r k (p/2) := by
  classical
  obtain ⟨S,hS,cardS⟩ := interval_fiber (by omega : 0<k) hp
  let e := ZMod.chineseRemainder cop
  let pack (u : ℕ × ZMod p) := e.symm ((u.1:ZMod p)*u.2,(u.1:ZMod w))
  let A := (T ×ˢ S).image pack
  have inj : Set.InjOn pack ((T ×ˢ S : Finset (ℕ × ZMod p)) : Set (ℕ × ZMod p)) := by
    rintro ⟨i,x⟩ hi ⟨j,y⟩ hj h
    have eq := e.symm.injective h
    have it := (mem_product.mp hi).1
    have jt := (mem_product.mp hj).1
    have tags : (i:ZMod w)=(j:ZMod w) := congrArg Prod.snd eq
    obtain rfl := (tag i it j jt i it (by rw [tags])).1
    exact Prod.ext rfl ((unit i it).mul_right_inj.mp (congrArg Prod.fst eq))
  refine ⟨A,?_,?_,?_⟩
  · apply free_of_slices hk e (·∈T) Nat.cast Nat.cast unit tag hS
    rintro z hz
    obtain ⟨⟨i,s⟩,h,rfl⟩ := mem_image.mp hz
    exact ⟨i,(mem_product.mp h).1,s,(mem_product.mp h).2,by simp [pack],by simp [pack]⟩
  · simp only [A,card_image_of_injOn inj,card_product,cardS]
  · intro g
    let bad := T.filter (fun t => g*t∉T)
    have cover : A.filter (fun x => (g:ZMod (p*w))*x∉A) ⊆ (bad ×ˢ S).image pack := by
      intro z hz
      obtain ⟨hz,miss⟩ := mem_filter.mp hz
      obtain ⟨⟨t,s⟩,ht,rfl⟩ := mem_image.mp hz
      obtain ⟨ht,hs⟩ := mem_product.mp ht
      have leaves : g*t∉T := by
        intro stays
        apply miss
        apply mem_image.mpr
        refine ⟨(g*t,s),mem_product.mpr ⟨stays,hs⟩,?_⟩
        apply e.injective
        ext <;> simp [pack,mul_assoc]
      exact mem_image.mpr ⟨(t,s),mem_product.mpr ⟨mem_filter.mpr ⟨ht,leaves⟩,hs⟩,rfl⟩
    calc
      _ ≤ ((bad ×ˢ S).image pack).card := card_le_card cover
      _ ≤ (bad ×ˢ S).card := card_image_le
      _ = _ := by rw [card_product,cardS]

/-- A prime avoiding every positive integer in a finite list can be chosen
within a linear bound in the sum of their logarithms. -/
theorem small_avoiding_prime : ∃ C : ℕ, ∀ (D : Finset ℕ) (M : ℕ),
    (∀ d∈D, 0<d ∧ d≤M) → ∃ W : ℕ, W.Prime ∧
      (W:ℝ)≤C+2*((D.card:ℝ)*Real.log M)+2 ∧ ∀ d∈D, ¬W∣d := by
  classical
  obtain ⟨C,hC⟩ := Filter.eventually_atTop.mp
    (Nat.tendsto_log_primorial_div_atTop.eventually_const_lt (by norm_num : (1:ℝ)/2<1))
  refine ⟨C,?_⟩
  intro D M good
  let P := ∏ d∈D,d
  have pp : 0<P := prod_pos (fun d hd => (good d hd).1)
  have lp : Real.log (P:ℝ)≤(D.card:ℝ)*Real.log M := by
    dsimp [P]
    rw [Nat.cast_prod,Real.log_prod (fun d hd => by exact_mod_cast (good d hd).1.ne')]
    calc
      _ ≤ ∑ _∈D,Real.log M := sum_le_sum (fun d hd =>
        Real.log_le_log (by exact_mod_cast (good d hd).1) (by exact_mod_cast (good d hd).2))
      _ = _ := by simp
  let R := C+⌈2*Real.log (P:ℝ)⌉₊+1
  have rpos : 0<(R:ℝ) := by exact_mod_cast (show 0<R by dsimp [R]; omega)
  have cr : C≤R := by dsimp [R]; omega
  have lower := (lt_div_iff₀ rpos).mp (hC R cr)
  have ll : 2*Real.log (P:ℝ)<R := by
    have up := Nat.le_ceil (2*Real.log (P:ℝ))
    dsimp [R]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) C]
  have pl : P<primorial R := by
    by_contra! h
    have mono := Real.log_le_log (by exact_mod_cast primorial_pos R : 0<(primorial R:ℝ))
      (by exact_mod_cast h : (primorial R:ℝ)≤P)
    linarith
  have wit : ∃ w∈Nat.primesLE R, ¬w∣P := by
    by_contra! h
    have dv : primorial R∣P := by
      rw [primorial_eq_prod_primesLE]
      exact prod_primes_dvd _ (fun w hw => (Nat.prime_of_mem_primesLE hw).prime) h
    exact (Nat.not_le_of_gt pl) (Nat.le_of_dvd pp dv)
  obtain ⟨w,hw,hn⟩ := wit
  obtain ⟨wr,wp⟩ := Nat.mem_primesLE.mp hw
  refine ⟨w,wp,?_,fun d hd dv => hn (dv.trans (dvd_prod_of_mem _ hd))⟩
  have lc : 0≤2*Real.log (P:ℝ) := by
    apply mul_nonneg (by norm_num)
    exact Real.log_nonneg (by exact_mod_cast pp)
  have ceil := Nat.ceil_lt_add_one lc
  have cast : (w:ℝ)≤R := by exact_mod_cast wr
  dsimp [R] at cast
  push_cast at cast
  linarith

/-- Every finite progression-free set of integer labels has a prime cyclic
model of the same labels, with modulus controlled by the number and size of
the ordinary midpoint defects. The extra integer b may also be avoided. -/
theorem compressed_tags : ∃ C : ℕ, ∀ (T : Finset ℕ) (M b : ℕ), 0<b →
    (∀ t∈T,t≤M) → (∀ i∈T, ∀ j∈T, ∀ l∈T, i+l=j+j → i=j ∧ l=j) →
    ∃ W : ℕ, W.Prime ∧ ¬W∣b ∧
      (W:ℝ) ≤ C+2*((T.card^3+1:ℕ):ℝ)*Real.log (max b (2*M):ℕ)+2 ∧
      ∀ i∈T, ∀ j∈T, ∀ l∈T, (i:ZMod W)+l=(j:ZMod W)+j → i=j ∧ l=j := by
  classical
  obtain ⟨C,hC⟩ := small_avoiding_prime
  refine ⟨C,?_⟩
  intro T M b bp bound free
  let words := T ×ˢ (T ×ˢ T)
  let defect (x : ℕ × ℕ × ℕ) : ℤ := x.1+(x.2.2:ℤ)-2*(x.2.1:ℤ)
  let diffs := (words.image (fun x => (defect x).natAbs)).erase 0
  let D := insert b diffs
  have sizes : ∀ d∈D, 0<d ∧ d≤max b (2*M) := by
    intro d hd
    rcases mem_insert.mp hd with rfl|h
    · exact ⟨bp,le_max_left _ _⟩
    obtain ⟨nz,rest⟩ := mem_erase.mp h
    obtain ⟨⟨i,j,l⟩,hm,rfl⟩ := mem_image.mp rest
    obtain ⟨hi,hjl⟩ := mem_product.mp hm
    obtain ⟨hj,hl⟩ := mem_product.mp hjl
    have bi := bound _ hi
    have bj := bound _ hj
    have bl := bound _ hl
    refine ⟨Nat.pos_of_ne_zero nz,le_trans ?_ (le_max_right _ _)⟩
    dsimp [defect] at *
    omega
  obtain ⟨W,wp,wsize,avoids⟩ := hC D (max b (2*M)) sizes
  have dc : D.card≤T.card^3+1 := by
    calc
      _ ≤ diffs.card+1 := card_insert_le _ _
      _ ≤ words.card+1 := Nat.add_le_add_right
        (le_trans card_erase_le card_image_le) _
      _ = _ := by simp [words,pow_succ,mul_assoc]
  have logpos : 0≤Real.log (max b (2*M):ℕ) :=
    Real.log_nonneg (by exact_mod_cast (show 1≤max b (2*M) from bp.trans_le (le_max_left _ _)))
  refine ⟨W,wp,avoids b (mem_insert_self _ _),?_,?_⟩
  · calc
      _ ≤ _ := wsize
      _ ≤ _ := by
        have cmp := mul_le_mul_of_nonneg_right (by exact_mod_cast dc : (D.card:ℝ)≤(T.card^3+1:ℕ)) logpos
        linarith
  · intro i hi j hj l hl modrel
    apply free i hi j hj l hl
    by_contra ne
    let e := defect (i,j,l)
    have enz : e.natAbs≠0 := by dsimp [e,defect]; omega
    have de : e.natAbs∈D := mem_insert_of_mem (mem_erase.mpr ⟨enz,
      mem_image.mpr ⟨(i,j,l),mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hl⟩⟩,rfl⟩⟩)
    apply avoids _ de
    apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_natAbs.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd e W).mp
    change ((i+(l:ℤ)-2*(j:ℤ):ℤ):ZMod W)=0
    push_cast
    linear_combination modrel

end Erdos142General.OrbitCaps
