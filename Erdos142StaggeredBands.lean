import Erdos142OrbitCaps

/-! A coordinated residue shift on four separated bands packs a cyclic
three-term cap into an ordinary interval. -/

namespace Erdos142StaggeredBands
open Finset Erdos142General Erdos142General.Folds
open scoped Classical

private def digits (b g : ℕ) (i : Fin 4) : Finset ℕ :=
  if i=0 ∨ i=3 then range b else range g ∪ Ico (b-g) b

private def sites (b g : ℕ) := univ.sigma (digits b g)

private def code (b : ℕ) (z : (_i : Fin 4) × ℕ) := 2*b*z.1.val + z.2

private def phase {p : ℕ} (g : ℕ) (z : (_i : Fin 4) × ℕ) : ZMod p :=
  (z.2 : ZMod p) - (z.1.val : ZMod p) * (g : ZMod p)

private theorem bounds {b g : ℕ} (hg : 2*g≤b) {z : (_i : Fin 4) × ℕ}
    (hz : z∈sites b g) :
    z.2<b ∧ (z.1=0 ∨ z.1=3 ∨ z.2<g ∨ b≤z.2+g) := by
  have h := (mem_sigma.mp hz).2
  by_cases endp : z.1=0 ∨ z.1=3
  · simp only [digits,ite_true, endp] at h
    exact ⟨mem_range.mp h,endp.elim Or.inl (fun e=>Or.inr (Or.inl e))⟩
  · simp only [digits,ite_false, endp,mem_union,mem_range,mem_Ico] at h
    omega

private theorem size (b g : ℕ) (hg : 2*g≤b) : (sites b g).card=2*b+4*g := by
  have dis : Disjoint (range g) (Ico (b-g) b) := disjoint_left.mpr fun x hx hy=>by
    have := mem_range.mp hx
    have := (mem_Ico.mp hy).1
    omega
  have sz : (range g ∪ Ico (b-g) b).card=2*g := by
    rw [card_union_of_disjoint dis,card_range,Nat.card_Ico]
    omega
  simp [sites,card_sigma,Fin.sum_univ_four,digits,sz]
  omega

private theorem no_mod {p : ℕ} [NeZero p] {v : ℤ} (h : (v : ZMod p)=0)
    (lo : -(p:ℤ)<v) (hi : v<(p:ℤ)) : v=0 := by
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp h
  rcases lt_trichotomy v 0 with neg|eq|pos
  · have d : (p:ℤ) ∣ -v := dvd_neg.mpr dvd
    have := Int.le_of_dvd (by omega : 0 < -v) d
    omega
  · exact eq
  · have := Int.le_of_dvd pos dvd
    omega

private theorem phase_copies {p b g : ℕ} [NeZero p] (_hg : 0<g)
    (small : 2*g≤p) (wide : 2*g≤b) (narrow : b≤2*p)
    {x y z : (_i : Fin 4) × ℕ} (hx : x∈sites b g) (hy : y∈sites b g) (hz : z∈sites b g)
    (ordered : code b x≤code b y) (mid : code b x+code b z=2*code b y)
    (same : phase (p:=p) g y=phase g x) : code b x=code b y := by
  obtain ⟨hx',_⟩ := bounds wide hx
  obtain ⟨hy',edge⟩ := bounds wide hy
  obtain ⟨hz',_⟩ := bounds wide hz
  have x4 := x.1.isLt
  have y4 := y.1.isLt
  have z4 := z.1.isLt
  dsimp only [code] at ordered mid ⊢
  have sum1 : 2*b*(x.1.val+z.1.val)+(x.2+z.2)=
      2*b*(2*y.1.val)+(2*y.2) := by linarith only [mid]
  have digitpair : x.1.val+z.1.val=2*y.1.val := by
    have d := congrArg (fun n : ℕ=> n/(2*b)) sum1
    simpa only [Nat.mul_add_div (by omega : 0<2*b),Nat.div_eq_of_lt (by omega : x.2+z.2<2*b),
      Nat.div_eq_of_lt (by omega : 2*y.2<2*b),Nat.add_zero] using d
  have loc : x.2+z.2=2*y.2 := by
    rw [digitpair] at sum1
    omega
  have ord : x.1.val≤y.1.val := by
    by_contra! hn
    have hmul := Nat.mul_le_mul_left (2*b) hn
    rw [Nat.mul_succ] at hmul
    omega
  have steps : x.1.val=y.1.val ∨ x.1.val+1=y.1.val := by omega
  have phaseInt : ((((y.2:ℤ)-x.2)-((y.1.val:ℤ)-x.1.val)*(g:ℤ) : ℤ):ZMod p)=0 := by
    push_cast
    dsimp [phase] at same
    linear_combination same
  rcases steps with eq|step
  · have zEq : z.1.val=y.1.val := by omega
    rw [eq,sub_self,zero_mul,sub_zero] at phaseInt
    have zero := no_mod phaseInt (by omega) (by omega)
    rw [eq]
    omega
  · have yne : y.1≠0 ∧ y.1≠3 := by
      constructor <;> intro he <;> have := congrArg Fin.val he <;> simp at this <;> omega
    have short : - (g:ℤ) < (y.2:ℤ)-x.2 ∧ (y.2:ℤ)-x.2<g := by
      rcases edge with h|h|h|h <;> omega
    have neq : (y.1.val:ℤ)-(x.1.val:ℤ)=1 := by omega
    rw [neq,one_mul] at phaseInt
    have := no_mod phaseInt (by omega) (by omega)
    omega

private theorem cap {p b g : ℕ} [NeZero p] (hg : 0<g) (small : 2*g≤p) (wide : 2*g≤b)
    (narrow : b≤2*p) (P : Finset (ZMod p)) (pf : Free 3 P) (s : ZMod p) :
    APFree 3 (((sites b g).filter (fun z=>s+phase g z∈P)).image (code b)) := by
  intro a d line
  obtain ⟨x,hx,xe⟩ := mem_image.mp (line 0 (by decide))
  obtain ⟨y,hy,ye⟩ := mem_image.mp (line 1 (by decide))
  obtain ⟨z,hz,ze⟩ := mem_image.mp (line 2 (by decide))
  obtain ⟨hx,xp⟩ := mem_filter.mp hx
  obtain ⟨hy,yp⟩ := mem_filter.mp hy
  obtain ⟨hz,zp⟩ := mem_filter.mp hz
  have mid : code b x+code b z=2*code b y := by omega
  have x' := (bounds wide hx).1
  have y' := (bounds wide hy).1
  have z' := (bounds wide hz).1
  dsimp only [code] at mid
  have total : 2*b*(x.1.val+z.1.val)+(x.2+z.2)=
       2*b*(2*y.1.val)+2*y.2 := by linarith only [mid]
  have lab : x.1.val+z.1.val=2*y.1.val := by
    have eq := congrArg (fun n : ℕ=>n/(2*b)) total
    simpa only [Nat.mul_add_div (by omega : 0<2*b),Nat.div_eq_of_lt (by omega : x.2+z.2<2*b),
      Nat.div_eq_of_lt (by omega : 2*y.2<2*b),Nat.add_zero] using eq
  rw [lab] at total
  have loc : x.2+z.2=2*y.2 := by omega
  have ef : phase (p:=p) g x + phase g z=2*phase g y := by
    have h1 : (x.1.val:ZMod p)+z.1.val=2*(y.1.val:ZMod p) := by simpa using congrArg (fun v : ℕ=>(v:ZMod p)) lab
    have h2 : (x.2:ZMod p)+z.2=2*(y.2:ZMod p) := by simpa using congrArg (fun v : ℕ=>(v:ZMod p)) loc
    dsimp only [phase]
    linear_combination h2 - (g:ZMod p)*h1
  have zero := pf (s+phase g x) (phase g y-phase g x) (fun j hj=>by
    interval_cases j
    · simpa using xp
    · convert yp using 1; push_cast; ring
    · convert zp using 1; push_cast; linear_combination -ef)
  have same := sub_eq_zero.mp zero
  have eq := phase_copies hg small wide narrow hx hy hz (by omega) mid same
  omega

/-- Four bands of width b separated by gaps of width b. The two outer
bands use all b positions. The two inner bands use their g sites at each end. -/
theorem four_bands {p b g : ℕ} [NeZero p] (hg : 0<g) (small : 2*g≤p) (wide : 2*g≤b)
    (narrow : b≤2*p) (P : Finset (ZMod p)) (pf : Free 3 P) :
    (2*b+4*g)*P.card ≤ p*r 3 (7*b) := by
  classical
  let T (s : ZMod p) := (sites b g).filter (fun z=>s+phase g z∈P)
  have shift (z : (_i : Fin 4) × ℕ) : (∑s : ZMod p, if s+phase g z∈P then 1 else 0 : ℕ)=P.card := by
    have h := Equiv.sum_comp (Equiv.addRight (phase g z)) (fun s=>if s∈P then 1 else (0:ℕ))
    change (∑u : ZMod p, if u+phase g z∈P then 1 else 0 : ℕ)=
      (∑u : ZMod p,if u∈P then 1 else 0) at h
    exact h.trans (by simp)
  obtain ⟨s,_,best⟩ := univ.exists_max_image (fun s=>(T s).card) univ_nonempty
  have avg : (2*b+4*g)*P.card≤p*(T s).card := by
    calc
      _ = ∑z∈sites b g,∑u : ZMod p,if u+phase g z∈P then 1 else 0 := by simp [shift,size _ _ wide]
      _ = ∑u : ZMod p,(T u).card := by rw [sum_comm]; simp [T]
      _ ≤ ∑_u : ZMod p,(T s).card := sum_le_sum best
      _ = _ := by simp [ZMod.card]
  have inj : Set.InjOn (code b) (T s) := by
    intro x hx y hy eq
    have xl := (bounds wide (mem_filter.mp hx).1).1
    have yl := (bounds wide (mem_filter.mp hy).1).1
    have ix := congrArg (fun n=>n/(2*b)) eq
    simp only [code,Nat.mul_add_div (by omega : 0<2*b),Nat.div_eq_of_lt (by omega : x.2<2*b),
      Nat.div_eq_of_lt (by omega : y.2<2*b),Nat.add_zero] at ix
    have labels := Fin.ext ix
    have digits' : x.2=y.2 := by
      dsimp only [code] at eq
      rw [ix] at eq
      omega
    exact Sigma.ext labels (by simpa [heq_eq_eq] using digits')
  have fit : (T s).image (code b)⊆range (7*b) := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    have bound := (bounds wide (mem_filter.mp hz).1).1
    have lab := Nat.mul_le_mul_left (2*b) (show z.1.val≤3 by omega)
    exact mem_range.mpr (by dsimp only [code]; omega)
  have sz := le_r fit (cap hg small wide narrow P pf s)
  rw [card_image_of_injOn inj] at sz
  exact avg.trans (Nat.mul_le_mul_left p sz)

/-- At length 8p the transfer factor tends to 30/7 as p grows. -/
theorem eight_periods {p : ℕ} [NeZero p] (hp : 2≤p) (P : Finset (ZMod p)) (pf : Free 3 P) :
    (2*(8*p/7)+4*(p/2))*P.card ≤ p*r 3 (8*p) := by
  have low := four_bands (g:=p/2) (b:=8*p/7) (by omega) (by omega) (by omega) (by omega) P pf
  exact low.trans (Nat.mul_le_mul_left p (r_mono 3 (by omega)))

private def threeSites (u : ℕ) : Finset ℕ :=
  (range (12*u) ∪ Ico (27*u) (34*u)) ∪ Ico (41*u) (48*u)

private def band (u n : ℕ) : ℕ := if n<12*u then 0 else if n<34*u then 1 else 2

private def threePhase {p : ℕ} (u n : ℕ) : ZMod p :=
  (n : ZMod p) - (band u n : ZMod p)*(15*(u:ZMod p))

private theorem three_size (u : ℕ) : (threeSites u).card=26*u := by
  have left : Disjoint (range (12*u)) (Ico (27*u) (34*u)) :=
    disjoint_left.mpr fun x hx hy=>by
      have := mem_range.mp hx
      have := (mem_Ico.mp hy).1
      omega
  have right : Disjoint (range (12*u) ∪ Ico (27*u) (34*u)) (Ico (41*u) (48*u)) :=
    disjoint_left.mpr fun x hx hy=>by
      simp only [mem_union,mem_range,mem_Ico] at hx hy
      omega
  simp only [threeSites,card_union_of_disjoint right,card_union_of_disjoint left,card_range,Nat.card_Ico]
  omega

private theorem label_cases {u x : ℕ} (hx : x∈threeSites u) :
    (band u x=0 ∧ x<12*u) ∨ (band u x=1 ∧ 27*u≤x ∧ x<34*u) ∨
      (band u x=2 ∧ 41*u≤x ∧ x<48*u) := by
  simp only [threeSites,mem_union,mem_range,mem_Ico] at hx
  unfold band
  split_ifs <;> omega

private theorem three_cap {p u : ℕ} [NeZero p] (hu : 6*u≤p) (P : Finset (ZMod p))
    (pf : Free 3 P) (s : ZMod p) :
    APFree 3 ((threeSites u).filter (fun x=>s+threePhase u x∈P)) := by
  intro a d line
  obtain ⟨h₀,p₀⟩ := mem_filter.mp (line 0 (by decide))
  obtain ⟨h₁,p₁⟩ := mem_filter.mp (line 1 (by decide))
  obtain ⟨h₂,p₂⟩ := mem_filter.mp (line 2 (by decide))
  simp only [zero_mul,add_zero,one_mul] at h₀ p₀ h₁ p₁
  have geometry :
      (band u a=band u (a+d) ∧ band u a=band u (a+2*d) ∧ d<p) ∨
      (band u a=0 ∧ band u (a+d)=1 ∧ band u (a+2*d)=2 ∧ 15*u<d ∧ d<21*u) := by
    rcases label_cases h₀ with h|h|h <;> rcases label_cases h₁ with h'|h'|h' <;>
      rcases label_cases h₂ with h''|h''|h'' <;> omega
  rcases geometry with ⟨same₁,same₂,short⟩|⟨first,second,last,lo,hi⟩
  · have zero := pf (s+threePhase u a) (d:ZMod p) (fun j hj=>by
      interval_cases j
      · simpa using p₀
      · convert p₁ using 1; simp only [threePhase,←same₁]; push_cast; ring
      · convert p₂ using 1; simp only [threePhase,←same₂]; push_cast; ring)
    by_contra! pos
    exact (Nat.not_le_of_gt short) (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff d p).mp zero))
  · have zero := pf (s+(a:ZMod p)) ((d:ZMod p)-15*(u:ZMod p)) (fun j hj=>by
      interval_cases j
      · simpa [threePhase,first] using p₀
      · convert p₁ using 1; simp only [threePhase,second]; push_cast; ring
      · convert p₂ using 1; simp only [threePhase,last]; push_cast; ring)
    have eq : (((d:ℤ)-15*(u:ℤ):ℤ):ZMod p)=0 := by simpa using zero
    have := no_mod eq (by omega) (by omega)
    omega

/-- Three unequal bands give the unrestricted coefficient 26 floor(p/6)/p,
tending to 13/3. Every mixed progression would have difference in the open
integer interval (15u,21u), which misses the required residue 15u mod p. -/
theorem staggered_three {p : ℕ} [NeZero p] (P : Finset (ZMod p)) (pf : Free 3 P) :
    (26*(p/6))*P.card≤p*r 3 (8*p) := by
  classical
  let u := p/6
  have hu : 6*u≤p := by dsimp [u]; omega
  let T (s : ZMod p) := (threeSites u).filter (fun z=>s+threePhase u z∈P)
  have shift (z : ℕ) : (∑s : ZMod p, if s+threePhase u z∈P then 1 else 0 : ℕ)=P.card := by
    have h := Equiv.sum_comp (Equiv.addRight (threePhase (p:=p) u z))
      (fun s : ZMod p=>if s∈P then 1 else (0:ℕ))
    change (∑v : ZMod p, if v+threePhase u z∈P then 1 else 0 : ℕ)=
      (∑v : ZMod p,if v∈P then 1 else 0) at h
    exact h.trans (by simp)
  obtain ⟨s,_,best⟩ := univ.exists_max_image (fun s=>(T s).card) univ_nonempty
  have avg : (26*u)*P.card≤p*(T s).card := by
    calc
      _ = ∑z∈threeSites u,∑v : ZMod p,if v+threePhase u z∈P then 1 else 0 := by simp [shift,three_size]
      _ = ∑v : ZMod p,(T v).card := by rw [sum_comm]; simp [T]
      _ ≤ ∑_v : ZMod p,(T s).card := sum_le_sum best
      _ = _ := by simp [ZMod.card]
  have fit : T s⊆range (8*p) := by
    intro x hx
    rcases label_cases (mem_filter.mp hx).1 with h|h|h <;> exact mem_range.mpr (by omega)
  exact avg.trans (Nat.mul_le_mul_left p (le_r fit (three_cap hu P pf s)))

end Erdos142StaggeredBands
