import Erdos142FractionalFibers
import Mathlib.Combinatorics.Hall.Finite

/-! Transport through two consecutive defect magnitudes. Two independent
functions prescribe the lower and upper endpoints of each local fiber. -/
noncomputable section
namespace Erdos142LocalTransport
open Finset Erdos142General
open scoped Classical

/-- Ordered congruent integers differ by one radix, two radices, or at least
three radices. -/
private theorem split_gap {u v q : ℕ} (e : Nat.ModEq q u v) (lt : u<v) :
    v=u+q ∨ v=u+2*q ∨ u+3*q≤v := by
  obtain ⟨d,hd⟩ := e.dvd'
  have iden : v=u+q*d := by omega
  rcases d with _|d
  · simp only [Nat.mul_zero,Nat.add_zero] at iden; omega
  rcases d with _|d
  · left; simpa using iden
  rcases d with _|d
  · right; left; omega
  · right; right
    have h := Nat.mul_le_mul_left q (show 3≤d+1+1+1 by omega)
    omega

/-- A unit defect must pay a full unit of endpoint separation. A double
defect requires only the weak transport inequality. Higher multiples are
already separated. -/
theorem finite {A : Finset ℕ} {k N q : ℕ} (hk : 3≤k) (hq : 0<q)
    (fit : A⊆range N) (cap : APFree k A) (f g : ℕ→ℝ)
    (bounds : ∀x∈A,0≤f x ∧ f x≤1 ∧ 0≤g x ∧ g x≤1)
    (test : ∀x∈A,∀y∈A,∀z∈A,
      (x+z=2*y+q → 2*f y+2≤g x+g z) ∧
      (x+z+q=2*y → f x+f z+2≤2*g y) ∧
      (x+z=2*y+2*q → 2*f y≤g x+g z) ∧
      (x+z+2*q=2*y → f x+f z≤2*g y)) :
    2*(A.card:ℝ)+(∑x∈A,f x)-(∑x∈A,g x)≤2*r k (N+3*q) := by
  let width (x : ℕ) := 1+(f x-g x)/2
  let center (x : ℕ) := (x:ℝ)/q+3/2+(f x+g x)/4
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have bound (x) (hx : x∈A) : 0≤width x ∧ width x≤(k-1:ℕ) := by
    obtain ⟨f₀,f₁,g₀,g₁⟩ := bounds x hx
    have lim : (2:ℝ)≤(k-1:ℕ) := by exact_mod_cast (show 2≤k-1 by omega)
    dsimp only [width]; constructor <;> linarith
  have box (x) (hx : x∈A) : 1+width x/2≤center x ∧ center x+width x/2≤((N+3*q:ℕ):ℝ)/q := by
    obtain ⟨_,f₁,g₀,_⟩ := bounds x hx
    have base : (0:ℝ)≤(x:ℝ)/q := by positivity
    have size : (x:ℝ)/q≤(N:ℝ)/q :=
      div_le_div_of_nonneg_right (by exact_mod_cast (mem_range.mp (fit hx)).le) qr.le
    have nn : ((N+3*q:ℕ):ℝ)/q=(N:ℝ)/q+3 := by push_cast; field_simp
    dsimp only [width,center]; rw [nn]; constructor <;> linarith
  have pack := Erdos142FractionalFibers.variable_widths hk hq cap center width bound box
    (fun x hx y hy z hz e=>by
      obtain ⟨p₁,n₁,p₂,n₂⟩ := test x hx y hy z hz
      obtain ⟨fx₀,fx₁,gx₀,gx₁⟩ := bounds x hx
      obtain ⟨fy₀,fy₁,gy₀,gy₁⟩ := bounds y hy
      obtain ⟨fz₀,fz₁,gz₀,gz₁⟩ := bounds z hz
      have line (i : ℕ) (h : x+z+i*q=2*y) :
          2*((y:ℝ)/q)-(x:ℝ)/q-(z:ℝ)/q=i := by
        have h' : (x:ℝ)+z+i*q=2*y := by exact_mod_cast h
        field_simp; linarith only [h']
      have rev (i : ℕ) (h : x+z=2*y+i*q) :
          (x:ℝ)/q+(z:ℝ)/q-2*((y:ℝ)/q)=i := by
        have h' : (x:ℝ)+z=2*y+i*q := by exact_mod_cast h
        field_simp; linarith only [h']
      dsimp only [width,center]
      constructor
      · intro lt
        rcases split_gap e lt with h|h|h
        · have gap := line 1 (by simpa using h.symm)
          linarith only [gap,n₁ h.symm]
        · linarith only [line 2 h.symm,n₂ h.symm]
        · have rr : 3≤2*((y:ℝ)/q)-(x:ℝ)/q-(z:ℝ)/q := by
            have h' : (x:ℝ)+z+3*q≤2*y := by exact_mod_cast h
            field_simp; linarith only [h']
          linarith only [rr,fx₁,fz₁,gy₀]
      · intro lt
        rcases split_gap e.symm lt with h|h|h
        · have gap := rev 1 (by simpa using h)
          linarith only [gap,p₁ h]
        · linarith only [rev 2 h,p₂ h]
        · have rr : 3≤(x:ℝ)/q+(z:ℝ)/q-2*((y:ℝ)/q) := by
            have h' : 2*(y:ℝ)+3*q≤x+z := by exact_mod_cast h
            field_simp; linarith only [h']
          linarith only [rr,fy₁,gx₀,gz₀])
  simp only [width,sum_add_distrib,←sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at pack
  linarith only [pack]

/-- One directed edge of a signed triple of magnitude h. -/
def Edge (A : Finset ℕ) (h u v : ℕ) : Prop :=
  ∃x∈A,∃y∈A,∃z∈A,
    (x+z=2*y+h ∧ u=y ∧ (v=x ∨ v=z)) ∨
    (x+z+h=2*y ∧ (u=x ∨ u=z) ∧ v=y)

/-- A magnitude-2q edge or a pair with a charged endpoint of magnitude q. -/
def allowed (A : Finset ℕ) (q u v : ℕ) :=
  Edge A (2*q) u v ∨ (∃w∈A,Edge A q u w) ∨ (∃w∈A,Edge A q w v)

/-- The total shortage of destinations in any cut is at most twice the
additive deficit of the source cap at length N+3q. -/
theorem hall_cut {A : Finset ℕ} {k N q : ℕ} (hk : 3≤k) (hq : 0<q)
    (fit : A⊆range N) (cap : APFree k A) (S T : Finset ℕ) (ss : S⊆A) (ts : T⊆A)
    (all : ∀u∈S,∀v∈A,allowed A q u v→v∈T) :
    2*A.card+S.card≤2*r k (N+3*q)+T.card := by
  have baseline := (le_r fit cap).trans (r_mono k (show N≤N+3*q by omega))
  by_cases full : T=A
  · subst T
    have sc := card_le_card ss
    omega
  by_cases empty : S=∅
  · simp only [empty,card_empty,add_zero]
    omega
  obtain ⟨s,hs⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨v,hv,absent⟩ : ∃v∈A,v∉T := by
    by_contra! sub
    exact full (Subset.antisymm ts sub)
  let f (x : ℕ) : ℝ := if x∈S then 1 else 0
  let g (x : ℕ) : ℝ := if x∈T then 1 else 0
  have bounds (x : ℕ) : 0≤f x ∧ f x≤1 ∧ 0≤g x ∧ g x≤1 := by
    dsimp [f,g]; split_ifs <;> norm_num
  have unit {x y} (hx : x∈A) (hy : y∈A) (h : Edge A q x y) : f x=0 ∧ g y=1 := by
    have no : x∉S := fun e=>absent (all x e v hv (Or.inr (Or.inl ⟨y,hy,h⟩)))
    have yes := all s hs y hy (Or.inr (Or.inr ⟨x,hx,h⟩))
    simp [f,g,no,yes]
  have double {x y} (hy : y∈A) (h : Edge A (2*q) x y) : f x≤g y := by
    by_cases e : x∈S
    · simp [f,g,e,all x e y hy (Or.inl h)]
    · simpa [f,e] using (bounds y).2.2.1
  have pack := finite hk hq fit cap f g (fun x _=>bounds x) (fun x hx y hy z hz=>by
    have pos {n} (e : x+z=2*y+n) : Edge A n y x ∧ Edge A n y z :=
      ⟨⟨x,hx,y,hy,z,hz,Or.inl ⟨e,rfl,Or.inl rfl⟩⟩,
       ⟨x,hx,y,hy,z,hz,Or.inl ⟨e,rfl,Or.inr rfl⟩⟩⟩
    have neg {n} (e : x+z+n=2*y) : Edge A n x y ∧ Edge A n z y :=
      ⟨⟨x,hx,y,hy,z,hz,Or.inr ⟨e,Or.inl rfl,rfl⟩⟩,
       ⟨x,hx,y,hy,z,hz,Or.inr ⟨e,Or.inr rfl,rfl⟩⟩⟩
    refine ⟨fun e=>?_,fun e=>?_,fun e=>?_,fun e=>?_⟩
    · obtain ⟨a,b⟩ := pos e
      obtain ⟨m,l⟩ := unit hy hx a
      obtain ⟨_,r⟩ := unit hy hz b
      rw [m,l,r]; norm_num
    · obtain ⟨a,b⟩ := neg e
      obtain ⟨l,m⟩ := unit hx hy a
      obtain ⟨r,_⟩ := unit hz hy b
      rw [m,l,r]; norm_num
    · obtain ⟨a,b⟩ := pos e
      linarith only [double hx a,double hz b]
    · obtain ⟨a,b⟩ := neg e
      linarith only [double hy a,double hy b])
  have sf : (∑x∈A,f x)=(S.card:ℝ) := by simp [f,inter_eq_right.mpr ss]
  have sg : (∑x∈A,g x)=(T.card:ℝ) := by simp [g,inter_eq_right.mpr ts]
  rw [sf,sg] at pack
  exact_mod_cast (by linarith only [pack] :
    2*(A.card:ℝ)+S.card≤2*(r k (N+3*q):ℝ)+T.card)

/-- Distinct destinations can be chosen for all but twice the additive
deficit of the source. The right summand records exactly the available
unmatched slots. -/
theorem matching {A : Finset ℕ} {k N q : ℕ} (hk : 3≤k) (hq : 0<q)
    (fit : A⊆range N) (cap : APFree k A) :
    ∃F : A→ℕ⊕Fin (2*(r k (N+3*q)-A.card)), Function.Injective F ∧
      ∀x y,F x=Sum.inl y → y∈A ∧ allowed A q x y := by
  let d := 2*(r k (N+3*q)-A.card)
  let B (x : A) := A.filter (fun y=>allowed A q x y)
  let targets (x : A) := (B x).disjSum (univ : Finset (Fin d))
  have hall (S : Finset A) : S.card≤(S.biUnion targets).card := by
    by_cases empty : S=∅
    · simp [empty]
    obtain ⟨s,hs⟩ := nonempty_iff_ne_empty.mpr empty
    let V := S.image Subtype.val
    let T := S.biUnion B
    have vs : V⊆A := by
      intro x hx; obtain ⟨u,_,rfl⟩ := mem_image.mp hx; exact u.property
    have ts : T⊆A := by
      intro y hy; obtain ⟨u,_,hu⟩ := mem_biUnion.mp hy; exact (mem_filter.mp hu).1
    have cut := hall_cut hk hq fit cap V T vs ts (by
      intro x hx y hy e
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hy,e⟩⟩)
    have eq : S.biUnion targets=T.disjSum (univ : Finset (Fin d)) := by
      ext v
      cases v with
      | inl y => simp [targets,T]
      | inr i =>
        simp [targets]
        exact ⟨s.val,s.property,hs⟩
    rw [eq,card_disjSum,card_univ,Fintype.card_fin]
    have size : V.card=S.card := card_image_of_injective _ Subtype.val_injective
    have base := (le_r fit cap).trans (r_mono k (show N≤N+3*q by omega))
    dsimp only [d]; omega
  obtain ⟨F,inj,hits⟩ := (all_card_le_biUnion_card_iff_existsInjective' targets).mp hall
  refine ⟨F,inj,fun x y eq=>?_⟩
  have hit := hits x
  rw [eq] at hit
  simpa [targets,B] using hit

end Erdos142LocalTransport
