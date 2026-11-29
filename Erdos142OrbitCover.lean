import Erdos142PrimeOrbits

/-! Three zero-digit classes contain a joint additive translate of every
three exponents below m³. This reduces the number of frequency bins needed
for exact multiplicative symmetry in a prime field. -/
noncomputable section
namespace Erdos142OrbitCover
open Finset Erdos142General Erdos142General.Folds Erdos142PrimeOrbits
open scoped Classical

def digits (m : ℕ) : Finset ℕ :=
  (range (5*m^2)).image (fun i => m*i) ∪
    ((range (5*m) ×ˢ range m).image (fun v : ℕ×ℕ => m^2*v.1+v.2)) ∪
    ((range 5 ×ˢ range (m^2)).image (fun v : ℕ×ℕ => m^3*v.1+v.2))

theorem digit_count (m : ℕ) : (digits m).card≤15*m^2 := by
  unfold digits
  apply (card_union_le ..).trans
  apply (Nat.add_le_add (card_union_le ..) card_image_le).trans
  apply (Nat.add_le_add_right (Nat.add_le_add card_image_le card_image_le) _).trans
  simp [card_product]
  ring_nf
  rfl

private theorem round_up {m : ℕ} (mp : 0<m) (a : ℕ) : ∃d≤m, ∃q, a+d=m*q := by
  refine ⟨m-a%m,Nat.sub_le ..,a/m+1,?_⟩
  have x := Nat.mod_add_div a m
  have l := Nat.mod_lt a mp
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- The reduction modulo an arbitrary order h≤m³ needs no divisibility
hypothesis on m. Nonnegative representatives suffice for all three tags. -/
theorem simultaneous {m a b c : ℕ} (mp : 0<m) (ha : a<m^3) (hb : b<m^3) (hc : c<m^3) :
    ∃t : ℕ, t+a∈digits m ∧ t+b∈digits m ∧ t+c∈digits m := by
  obtain ⟨d₀,h₀,q₀,e₀⟩ := round_up mp a
  obtain ⟨d₁,h₁,q₁,e₁⟩ := round_up mp ((b+d₀)/m)
  let s := d₀+m*d₁
  obtain ⟨d₂,h₂,q₂,e₂⟩ := round_up mp ((c+s)/m^2)
  let t := s+m^2*d₂
  have bn := Nat.mod_add_div (b+d₀) m
  have cn := Nat.mod_add_div (c+s) (m^2)
  have eA : t+a=m*(q₀+d₁+m*d₂) := by
    dsimp [t,s]
    linear_combination e₀
  have eB : t+b=m^2*(q₁+d₂)+(b+d₀)%m := by
    dsimp [t,s]
    linear_combination m*e₁-bn
  have eC : t+c=m^3*q₂+(c+s)%m^2 := by
    dsimp only [t]
    linear_combination m^2*e₂-cn
  have lim : t≤3*m^3 := by
    have one : 1≤m := mp
    have a₁ := Nat.mul_le_mul_left m h₁
    have a₂ := Nat.mul_le_mul_left (m^2) h₂
    dsimp [t,s]
    nlinarith only [h₀,a₁,a₂,Nat.pow_le_pow_right mp (by decide : 1≤3),
      Nat.pow_le_pow_right mp (by decide : 2≤3)]
  have la : q₀+d₁+m*d₂<5*m^2 := by
    apply (Nat.mul_lt_mul_left mp).mp
    nlinarith only [eA,ha,lim,pow_pos mp 3]
  have lb : q₁+d₂<5*m := by
    apply (Nat.mul_lt_mul_left (pow_pos mp 2)).mp
    nlinarith only [eB,hb,lim,pow_pos mp 3,Nat.zero_le ((b+d₀)%m)]
  have lc : q₂<5 := by
    apply (Nat.mul_lt_mul_left (pow_pos mp 3)).mp
    nlinarith only [eC,hc,lim,pow_pos mp 3,Nat.zero_le ((c+s)%m^2)]
  refine ⟨t,mem_union_left _ (mem_union_left _ ?_),mem_union_left _ (mem_union_right _ ?_),mem_union_right _ ?_⟩
  · exact mem_image.mpr ⟨_,mem_range.mpr la,eA.symm⟩
  · exact mem_image.mpr ⟨(q₁+d₂,(b+d₀)%m),mem_product.mpr ⟨mem_range.mpr lb,mem_range.mpr (Nat.mod_lt _ mp)⟩,eB.symm⟩
  · exact mem_image.mpr ⟨(q₂,(c+s)%m^2),mem_product.mpr ⟨mem_range.mpr lc,
      mem_range.mpr (Nat.mod_lt _ (pow_pos mp 2))⟩,eC.symm⟩

variable {p : ℕ} [Fact p.Prime]

/-- For an h-th root of exact order, a fixed fraction depending only on h
of the unrestricted half-interval extremum survives exact multiplicative
invariance. The exponent in the cost is O(h^(2/3)) for m=ceil(cuberoot h). -/
theorem invariant {k h m : ℕ} (hk : 3≤k) (hp : 0<h) (mp : 0<m) (hm : h≤m^3)
    (g : ZMod p) (prim : IsPrimitiveRoot g h)
    (large : (Erdos142UnityTags.obstruction h).natAbs<p) (big : 16*h^3≤p) :
    ∃A : Finset (ZMod p), Free k A ∧ A.image (g*·)=A ∧
      h*r k (p/2) ≤ (16*h^3)^(15*m^2)*A.card := by
  let T := (range h).image (g^·)
  let L := (digits m).image (g^·)
  have nz : g≠0 := (prim.isUnit hp.ne').ne_zero
  have nt : T.Nonempty := ⟨_,mem_image_of_mem _ (mem_range.mpr hp : 0∈range h)⟩
  have card : T.card=h := by
    rw [show T=(range h).image (g^·) from rfl,card_image_of_injOn,card_range]
    intro a ha b hb eq
    exact prim.pow_inj (mem_range.mp ha) (mem_range.mp hb) eq
  have pw (t:T) : t.val^h=1 := by
    obtain ⟨i,_,eq⟩ := mem_image.mp t.property
    rw [←eq,←pow_mul,Nat.mul_comm,pow_mul,prim.pow_eq_one,one_pow]
  have cover (i j k:T) : ∃γ:ZMod p, γ≠0 ∧ γ*i.val∈L ∧ γ*j.val∈L ∧ γ*k.val∈L := by
    obtain ⟨a,ha,ea⟩ := mem_image.mp i.property
    obtain ⟨b,hb,eb⟩ := mem_image.mp j.property
    obtain ⟨c,hc,ec⟩ := mem_image.mp k.property
    obtain ⟨t,ua,ub,uc⟩ := simultaneous mp ((mem_range.mp ha).trans_le hm)
      ((mem_range.mp hb).trans_le hm) ((mem_range.mp hc).trans_le hm)
    refine ⟨g^t,pow_ne_zero _ nz,?_,?_,?_⟩
    · rw [←ea,←pow_add]; exact mem_image_of_mem _ ua
    · rw [←eb,←pow_add]; exact mem_image_of_mem _ ub
    · rw [←ec,←pow_add]; exact mem_image_of_mem _ uc
  have tag (i j k:T) (eq : i.val+k.val=j.val+j.val) : i=j ∧ k=j := by
    obtain ⟨a,b⟩ := Erdos142UnityTags.eventually_rigid hp large _ _ _ (pw i) (pw j) (pw k) eq
    exact ⟨Subtype.ext a,Subtype.ext b⟩
  have ut (t:T) : t.val≠0 := by
    intro eq
    have e := pw t
    rw [eq,zero_pow hp.ne'] at e
    exact zero_ne_one e
  obtain ⟨A,af,count,st⟩ := transfer hk T L nt cover ut tag (by simpa [card] using big)
  have closed (t : ZMod p) (ht : t∈T) : g*t∈T := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    rw [←pow_succ']
    by_cases l : j+1<h
    · exact mem_image_of_mem _ (mem_range.mpr l)
    · have e : j+1=h := by have := mem_range.mp hj; omega
      rw [e,prim.pow_eq_one]
      exact mem_image.mpr ⟨0,mem_range.mpr hp,pow_zero _⟩
  refine ⟨A,af,st g nz closed,?_⟩
  rw [card] at count
  have hL : L.card≤15*m^2 := card_image_le.trans (digit_count m)
  exact count.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) hL))

end Erdos142OrbitCover
