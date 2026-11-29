import Erdos142PencilPatterns
import Erdos142PencilDecoding

/-! Nonzero linear forms on an affine plane, with a separate scalar source coordinate
for each form. Transverse endpoint tags have one common source check. Distinct
proportional endpoint tags have none, and a diagonal tag has q checks. -/
noncomputable section
namespace Erdos142AffinePencils
open Finset Erdos142IntersectionMoments Erdos142PencilPatterns
open scoped Classical

abbrev Vec (q : ℕ) := ZMod q × ZMod q
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime]

def dot (a v : Vec q) := a.1*v.1+a.2*v.2

def level (v : Vec q) (c : ZMod q) := univ.filter (fun a => dot a v=c)

private theorem mem_level (a v : Vec q) (c : ZMod q) : a∈level v c ↔ dot a v=c :=
  ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨mem_univ _,h⟩⟩

def pencil (v : Vec q) := level v 1

def det (x z : Vec q) := x.1*z.2 - x.2*z.1

def mid (x z : Vec q) : Vec q := ((x.1+z.1)/2,(x.2+z.2)/2)

theorem level_size (v : Vec q) (nv : v≠0) (c : ZMod q) : (level v c).card=q := by
  by_cases y : v.2=0
  · have x : v.1≠0 := fun h => nv (Prod.ext h y)
    let u (t : ZMod q) : Vec q := (c/v.1,t)
    have eq : level v c=univ.image u := by
      ext a
      simp only [mem_level,mem_univ,true_and,mem_image,u,dot,y,mul_zero,add_zero]
      constructor
      · intro e; exact ⟨a.2,Prod.ext ((div_eq_iff x).mpr e.symm) rfl⟩
      · rintro ⟨t,rfl⟩; exact div_mul_cancel₀ _ x
    rw [eq,card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h),card_univ,ZMod.card]
  · let u (t : ZMod q) : Vec q := (t,(c-t*v.1)/v.2)
    have eq : level v c=univ.image u := by
      ext a
      simp only [mem_level,mem_univ,true_and,mem_image,u,dot]
      constructor
      · intro e
        refine ⟨a.1,Prod.ext rfl ((div_eq_iff y).mpr ?_)⟩
        linear_combination -e
      · rintro ⟨t,rfl⟩; simp [div_mul_cancel₀ _ y]
    rw [eq,card_image_of_injective _ (fun _ _ h=>congrArg Prod.fst h),card_univ,ZMod.card]

theorem transverse_count (x : Vec q) (nx : x≠0) :
    ((univ : Finset (Vec q)).filter (fun z=>det x z≠0)).card=q^2-q := by
  let u : Vec q := (-x.2,x.1)
  have un : u≠0 := by
    intro e
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    exact nx (Prod.ext b (by simpa [u] using a))
  have eq : (univ.filter (fun z=>det x z=0))=level u 0 := by
    ext z
    rw [mem_level,mem_filter]
    simp only [mem_univ,true_and]
    rw [show det x z=dot z u by dsimp [det,dot,u]; ring]
  have card := card_filter_add_card_filter_not (s:=univ) (fun z : Vec q=>det x z=0)
  rw [eq,level_size _ un,card_univ,Fintype.card_prod,ZMod.card,←pow_two] at card
  change _ + _ = _ at card
  exact Nat.eq_sub_of_add_eq (by simpa only [ne_eq,add_comm] using card)

private theorem common (x z : Vec q) (h2 : (2:ZMod q)≠0) :
    pencil x∩pencil (mid x z)∩pencil z=pencil x∩pencil z := by
  ext a
  simp only [pencil,level,mem_inter,mem_filter,mem_univ,true_and]
  constructor
  · exact fun h=>⟨h.1.1,h.2⟩
  · intro ⟨hx,hz⟩
    refine ⟨⟨hx,?_⟩,hz⟩
    dsimp [dot,mid] at *
    field_simp
    linear_combination hx+hz

theorem transverse (x z : Vec q) (nz : det x z≠0) :
    (pencil x∩pencil z).card=1 := by
  let a : Vec q := ((z.2-x.2)/det x z,(x.1-z.1)/det x z)
  have eq : pencil x∩pencil z={a} := by
    ext u
    simp only [pencil,level,mem_inter,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro ⟨h₁,h₂⟩
      apply Prod.ext
      · apply (eq_div_iff nz).mpr; dsimp [dot,det] at *
        linear_combination z.2*h₁-x.2*h₂
      · apply (eq_div_iff nz).mpr; dsimp [dot,det] at *
        linear_combination x.1*h₂-z.1*h₁
    · rintro rfl
      dsimp [a,dot]; constructor <;> field_simp <;> dsimp [det] <;> ring
  simp [eq]

theorem proportional (x : Vec q) (t : ZMod q) (nt : t≠1) :
    pencil x∩pencil (t • x)=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨h₁,h₂⟩ := mem_inter.mp ha
  have one := (mem_filter.mp h₁).2
  have two := (mem_filter.mp h₂).2
  obtain eq : dot a (t • x)=t*dot a x := by dsimp [dot]; ring
  rw [eq,one,mul_one] at two
  exact nt two

/-- Conditional relative physical progression count at arbitrary affine tags. -/
def count (A : Finset (ZMod p)) (x z : Vec q) := avg (fun w : Vec q→ZMod p × ZMod p =>
  (∏ i∈pencil x,weight A (w i).1)*
  (∏ i∈pencil (mid x z),weight A (midpoint (w i).1 (w i).2))*
  (∏ i∈pencil z,weight A (w i).2))

theorem counts (A : Finset (ZMod p)) (ha : A.Nonempty) (p2 : (2:ZMod p)≠0)
    (q2 : (2:ZMod q)≠0) (free : ∀x∈A,∀y∈A,∀z∈A,x+z=y+y → x=y) :
    (∀ x z : Vec q,det x z≠0 → count A x z=(p:ℝ)/A.card^2) ∧
    (∀ x : Vec q,∀ t : ZMod q,t≠1 → count A x (t • x)=1) ∧
    (∀ x : Vec q,x≠0 → count A x x=((p:ℝ)/A.card^2)^q) := by
  have law (x z : Vec q) : count A x z = ((p:ℝ)/A.card^2)^(pencil x∩pencil z).card := by
    simpa only [count,common x z q2] using normalized A ha p2 free (pencil x) (pencil (mid x z)) (pencil z)
  refine ⟨fun x z h=>by rw [law,transverse x z h,pow_one],
    fun x t h=>by rw [law,proportional x t h,card_empty,pow_zero],?_⟩
  intro x nx
  rw [law,inter_self,pencil,level_size x nx]

private theorem zero_pencil : pencil (0 : Vec q)=∅ := by
  ext a
  simp [pencil,mem_level,dot]

private theorem reciprocity (a v : Vec q) : a∈pencil v ↔ v∈pencil a := by
  simp only [pencil,mem_level,dot,mul_comm]

private theorem parallel (a b : Vec q) (na : a≠0) (eq : det a b=0) :
    ∃t : ZMod q,b=t • a := by
  by_cases x : a.1=0
  · have y : a.2≠0 := fun h=>na (Prod.ext x h)
    have bx : b.1=0 := by
      dsimp [det] at eq
      simpa [x,y] using eq
    refine ⟨b.2/a.2,Prod.ext ?_ ?_⟩
    · change b.1=(b.2/a.2)*a.1; simp [x,bx]
    · change b.2=(b.2/a.2)*a.2; exact (div_mul_cancel₀ _ y).symm
  · refine ⟨b.1/a.1,Prod.ext ?_ ?_⟩
    · change b.1=(b.1/a.1)*a.1; exact (div_mul_cancel₀ _ x).symm
    · change b.2=(b.1/a.1)*a.2; field_simp; dsimp [det] at eq
      linear_combination eq

theorem incidences :
    (∀a : Vec q,(univ.filter (fun v=>a∈pencil v)).card≤q) ∧
    (∀a b : Vec q,a≠b → (univ.filter (fun v=>a∈pencil v ∧ b∈pencil v)).card≤1) := by
  have sets (a : Vec q) : univ.filter (fun v=>a∈pencil v)=pencil a := by
    ext v; simpa only [mem_filter,mem_univ,true_and] using reciprocity a v
  constructor
  · intro a
    rw [sets]
    by_cases z : a=0
    · simp [z,zero_pencil]
    · exact (level_size a z 1).le
  · intro a b ne
    have t : univ.filter (fun v=>a∈pencil v ∧ b∈pencil v)=pencil a∩pencil b := by
      ext v; simp only [mem_filter,mem_univ,true_and,mem_inter]
      exact and_congr (reciprocity a v) (reciprocity b v)
    rw [t]
    by_cases z : a=0
    · simp [z,zero_pencil]
    by_cases h : det a b=0
    · obtain ⟨s,rfl⟩ := parallel a b z h
      have ns : s≠1 := by rintro rfl; simp at ne
      simp [proportional a s ns]
    · exact (transverse a b h).le

open Erdos142PencilDecoding in
/-- A concrete affine-plane version of the source gain theorem, using all
q² tags and the q points on each nonempty affine line. -/
theorem source {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    (c : Vec q→V) (w : F→ℝ) (wn : ∀t,0≤w t) (mass : (∑t,w t)=1)
    (P : Finset (Vec q)) (Q : List (Vec q))
    (inside : ∀i∈Q,c i∈Submodule.span F {v | v∈P.toList.map c})
    (f : V→ℝ) (x : Vec q→V) {B t : ℝ} (bn : 0≤B) (tn : 0≤t)
    (base : ∀v,walk (uniform F) (P.toList.map c) f (x v)=B)
    (gain : ((q:ℝ)^2 + (q-1:ℕ)*P.card*t + ((1+t)^P.card-1))*B <
      ∑v : Vec q,mixed c (maskedLaw w (pencil v)) Q (mixed c (maskedLaw w (pencil v)) P.toList f) (x v)) :
    ∃i∈P,∃y,(1+t)*step (uniform F) (c i) f y < step w (c i) f y := by
  have h := incidences (q:=q)
  exact projective_source pencil c w wn mass P Q inside (q-1)
    (fun j _=>by simpa only [Nat.sub_add_cancel (Fact.out : q.Prime).one_le] using h.1 j)
    (fun i _ j _ ne=>h.2 i j ne) f x bn tn base (by
      simpa only [Fintype.card_prod,ZMod.card,Nat.cast_mul,pow_two] using gain)

/-- The times at which a nonzero affine coordinate is queried. -/
def times (k : ℕ) (a x d : Vec q) :=
  (range k).filter (fun j : ℕ=>a∈pencil (x+(j:ZMod q) • d))

private theorem times_mem (k j : ℕ) (a x d : Vec q) :
    j∈times k a x d ↔ j<k ∧ dot a x+(j:ZMod q)*dot a d=1 := by
  rw [times,mem_filter,mem_range,pencil,mem_level]
  rw [show dot a (x+(j:ZMod q) • d)=dot a x+(j:ZMod q)*dot a d by dsimp [dot]; ring]

private theorem times_shape (k : ℕ) (kq : k≤q) (a x d : Vec q) :
    times k a x d=range k ∨ (times k a x d).card≤1 := by
  by_cases slope : dot a d=0
  · by_cases onLine : dot a x=1
    · left; ext j; simp [times_mem,slope,onLine]
    · right
      have zero : times k a x d=∅ := by ext j; simp [times_mem,slope,onLine]
      simp [zero]
  · right; rw [Finset.card_le_one]
    intro j hj n hn
    obtain ⟨jk,ej⟩ := (times_mem ..).mp hj
    obtain ⟨nk,en⟩ := (times_mem ..).mp hn
    have same : (j:ZMod q)=(n:ZMod q) :=
      mul_right_cancel₀ slope (add_left_cancel (ej.trans en.symm))
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (jk.trans_le kq),Nat.mod_eq_of_lt (nk.trans_le kq)]
      using congrArg ZMod.val same

private theorem full_times (k : ℕ) (hk : 2≤k) (a x d : Vec q) :
    times k a x d=range k ↔ a∈pencil x∩pencil (x+d) := by
  have at0 := times_mem k 0 a x d
  have at1 := times_mem k 1 a x d
  have diag : dot a (x+d)=dot a x+dot a d := by dsimp [dot]; ring
  simp only [mem_inter,pencil,mem_level,diag]
  constructor
  · intro ok
    rw [ok] at at0 at1
    exact ⟨by simpa using (at0.mp (mem_range.mpr (by omega))).2,
      by simpa using (at1.mp (mem_range.mpr (by omega))).2⟩
  · intro ⟨e,f⟩
    have zero : dot a d=0 := by rw [e] at f; exact add_left_cancel (f.trans (add_zero 1).symm)
    ext j; simp [times_mem,e,zero]

/-- Every length 2≤k≤q admits the exact common-line factor. Set x,d are tag
coordinates; the finite source A lives in the independently chosen prime field p. -/
theorem pattern (A : Finset (ZMod p)) (ha : A.Nonempty) (k : ℕ) (hk : 2≤k) (kq : k≤q)
    (free : ∀x d : ZMod p,(∀j<k,x+(j:ZMod p)*d∈A) → d=0) (x d : Vec q) :
    avg (fun w : Vec q → ZMod p × ZMod p =>
      ∏a,∏j∈times k a x d,atTime A j (w a)) =
      ((p:ℝ)^(k-1)/(A.card:ℝ)^(k-1)/p)^(pencil x∩pencil (x+d)).card := by
  have h := all_lengths A ha k hk free (fun a=>times k a x d) (fun a=>times_shape k kq a x d)
  have sets : univ.filter (fun a=>times k a x d=range k)=pencil x∩pencil (x+d) := by
    ext a; simpa only [mem_filter,mem_univ,true_and] using full_times k hk a x d
  rw [sets] at h
  exact h

end Erdos142AffinePencils
