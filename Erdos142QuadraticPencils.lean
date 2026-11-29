import Erdos142QuadraticUniform

/-! Occupancy of pencils of finite-field lines on a quadratic hypersurface. -/

noncomputable section
namespace Erdos142QuadraticPencils
open Finset Erdos142General Erdos142DigitLines Module

variable {q D : ℕ} [Fact q.Prime]
local notation "V" => Fin D → ZMod q

private def line (x y : V) : Finset V := univ.image (fun t : ZMod q => x+t • (y-x))

private theorem on_left (x y : V) : x∈line x y := mem_image.mpr ⟨0,mem_univ _,by simp⟩

private theorem on_right (x y : V) : y∈line x y := mem_image.mpr ⟨1,mem_univ _,by simp⟩

private theorem line_symm (x y : V) : line x y=line y x := by
  have sub (x y : V) : line x y⊆line y x := by
    intro w h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨1-t,mem_univ _,by module⟩
  exact le_antisymm (sub x y) (sub y x)

private theorem same_line {x y z : V} (ne : z≠x) (h : z∈line x y) : line x z=line x y := by
  obtain ⟨t,_,rfl⟩ := mem_image.mp h
  have nt : t≠0 := by rintro rfl; simp at ne
  ext w
  constructor
  · intro hw
    obtain ⟨u,_,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨u*t,mem_univ _,by simp [mul_smul]⟩
  · intro hw
    obtain ⟨u,_,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨u/t,mem_univ _,by simp [smul_smul, nt]⟩

private theorem line_card {x y : V} (ne : y≠x) : (line x y).card=q := by
  have inj : Function.Injective (fun t : ZMod q => x+t • (y-x)) := by
    intro a b eq
    apply sub_eq_zero.mp
    have h : (a-b) • (y-x)=0 := by rw [sub_smul,add_left_cancel eq,sub_self]
    exact (smul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ne)
  simp [line,card_image_of_injective _ inj]

private def pencil (X : Finset V) (x : V) : Finset V := X.filter (fun y => line x y⊆X)

private theorem pencil_symm {X : Finset V} {x y : V} (hx : x∈X) (hy : y∈X) :
    y∈pencil X x ↔ x∈pencil X y := by simp [pencil, hx,hy,line_symm x y]

/-- If every line has occupancy at most b/a, every nontrivial pencil has occupancy
at most q/(q−1) times b/a. All its distinct lines have precisely one common point. -/
private theorem pencil_count (X : Finset V) (P : V → Prop) [DecidablePred P] (a b : ℕ)
    (line_bound : ∀ x y : V, y≠x → line x y⊆X → a*((line x y).filter P).card ≤ b*q)
    (x : V) (non : ∃ y∈pencil X x, y≠x) :
    (q-1)*a*((pencil X x).filter P).card ≤ b*q*(pencil X x).card := by
  classical
  let S := pencil X x
  let Z := (S.erase x).image (line x)
  have sizes (l) (hl : l∈Z) : ((S.erase x).filter (fun y => line x y = l)).card=q-1 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hl
    obtain ⟨ny,hy⟩ := mem_erase.mp hy
    have eql : (S.erase x).filter (fun z => line x z=line x y)=(line x y).erase x := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz,hEq⟩ := mem_filter.mp hz
        exact mem_erase.mpr ⟨(mem_erase.mp hz).1,hEq ▸ on_right x z⟩
      · intro h
        obtain ⟨nz,hzy⟩ := mem_erase.mp h
        have e := same_line nz hzy
        have sub := (mem_filter.mp hy).2
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨nz,mem_filter.mpr ⟨sub hzy, e ▸ sub⟩⟩,e⟩
    rw [eql,card_erase_of_mem (on_left x y),line_card ny]
  have size : Z.card*(q-1)≤S.card := by
    have h := card_eq_sum_card_fiberwise (s:=S.erase x) (t:=Z) (f:=line x) (fun y hy => mem_image_of_mem _ hy)
    simp only [sum_congr rfl sizes, sum_const,smul_eq_mul] at h
    exact h ▸ card_le_card (erase_subset x S)
  have cover : S.filter P ⊆ Z.biUnion (fun l => l.filter P) := by
    intro z hz
    obtain ⟨hz,hP⟩ := mem_filter.mp hz
    by_cases eq : z=x
    · obtain ⟨y,hy,ny⟩ := non
      exact mem_biUnion.mpr ⟨line x y,mem_image_of_mem _ (mem_erase.mpr ⟨ny,hy⟩),mem_filter.mpr ⟨eq ▸ on_left x y,hP⟩⟩
    · exact mem_biUnion.mpr ⟨line x z,mem_image_of_mem _ (mem_erase.mpr ⟨eq,hz⟩),mem_filter.mpr ⟨on_right x z,hP⟩⟩
  have sum : a*(S.filter P).card≤Z.card*(b*q) := calc
    _ ≤ a*∑ l∈Z,(l.filter P).card := Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_biUnion_le))
    _ = ∑ l∈Z,a*(l.filter P).card := Finset.mul_sum ..
    _ ≤ ∑ _l∈Z,b*q := sum_le_sum (by
      intro l hl
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hl
      exact line_bound x y (mem_erase.mp hy).1 (mem_filter.mp (mem_erase.mp hy).2).2)
    _ = _ := by simp
  calc
    _ = (q-1)*(a*(S.filter P).card) := by ring
    _ ≤ (q-1)*(Z.card*(b*q)) := Nat.mul_le_mul_left _ sum
    _ = b*q*(Z.card*(q-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ size

private theorem regular_count (X : Finset V) (P : V → Prop) [DecidablePred P] (a b d : ℕ)
    (dp : 0<d) (reg : ∀y∈X,(pencil X y).card=d)
    (est : ∀y∈X,(q-1)*a*((pencil X y).filter P).card≤b*q*(pencil X y).card) :
    (q-1)*a*(X.filter P).card ≤ b*q*X.card := by
  classical
  have flip : (∑ y∈X,((pencil X y).filter P).card) = (X.filter P).card*d := by
    let E := X.filter P
    have left (y : V) : ((pencil X y).filter P).card = ∑z∈E, if z∈pencil X y then 1 else 0 := by
      rw [sum_boole, Nat.cast_id]
      congr 1
      ext z
      simp only [pencil,mem_filter,E]
      tauto
    have right (z) (hz : z∈E) : (∑y∈X, if z∈pencil X y then 1 else 0)=d := by
      rw [sum_boole, Nat.cast_id, ←reg z (mem_filter.mp hz).1]
      congr 1
      ext y
      by_cases hy : y∈X
      · simp [hy,pencil_symm hy (mem_filter.mp hz).1]
      · simp [hy,pencil]
    simp_rw [left]
    rw [sum_comm,sum_congr rfl right]
    simp [E]
  have sum := sum_le_sum (s:=X) est
  simp only [←Finset.mul_sum, flip] at sum
  rw [sum_congr rfl reg] at sum
  simp only [sum_const,smul_eq_mul] at sum
  have plain : (q-1)*a*(X.filter P).card ≤ b*q*X.card := by
    apply Nat.le_of_mul_le_mul_right (c:=d) _ dp
    simpa only [Nat.mul_assoc] using sum
  exact plain

/-- Two pencils suffice when their cardinalities differ. Equal cardinalities give a regular
incidence relation, which can be averaged directly. -/
private theorem reflected_count (X : Finset V) (P : V → Prop) [DecidablePred P] (a b : ℕ)
    (line_bound : ∀ x y : V, y≠x → line x y⊆X → a*((line x y).filter P).card ≤ b*q)
    (non : ∀ x∈X, ∃y∈pencil X x,y≠x)
    (different : ∀ x∈X, ∀ y∈X, (pencil X x).card ≠ (pencil X y).card → y∈pencil X x) :
    (q-1)*a*(X.filter P).card ≤ 2*(b*q)*X.card := by
  classical
  by_cases nz : X.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp nz]
  obtain ⟨x,hx⟩ := nz
  let d := (pencil X x).card
  have dp : 0<d := by obtain ⟨u,hu,_⟩ := non x hx; exact card_pos.mpr ⟨u,hu⟩
  have est (y) (hy : y∈X) := pencil_count X P a b line_bound y (non y hy)
  by_cases reg : ∀y∈X,(pencil X y).card=d
  · exact (regular_count X P a b d dp reg est).trans (by rw [Nat.mul_assoc 2 (b*q) X.card]; omega)
  · push Not at reg
    obtain ⟨y,hy,neq⟩ := reg
    have cover : X.filter P ⊆ (pencil X x).filter P ∪ (pencil X y).filter P := by
      intro z hz
      obtain ⟨hz,hP⟩ := mem_filter.mp hz
      by_cases h : (pencil X z).card=d
      · exact mem_union_right _ (mem_filter.mpr ⟨different y hy z hz (by rwa [h]),hP⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨different x hx z hz (Ne.symm h),hP⟩)
    have sx : (pencil X x).card≤X.card := card_le_card (filter_subset ..)
    have sy : (pencil X y).card≤X.card := card_le_card (filter_subset ..)
    calc
      _ ≤ (q-1)*a*(((pencil X x).filter P).card+((pencil X y).filter P).card) :=
        Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le ..))
      _ ≤ b*q*(pencil X x).card + b*q*(pencil X y).card := by rw [Nat.mul_add]; exact Nat.add_le_add (est x hx) (est y hy)
      _ ≤ b*q*X.card+b*q*X.card := add_le_add (Nat.mul_le_mul_left _ sx) (Nat.mul_le_mul_left _ sy)
      _ = _ := by ring

def height (B : LinearMap.BilinForm (ZMod q) V) (L : V →ₗ[ZMod q] ZMod q) (x : V) := B x x + L x
private def derivative (B : LinearMap.BilinForm (ZMod q) V) (L : V →ₗ[ZMod q] ZMod q) (v x : V) := B x v+B v x+L v

private theorem shift (B : LinearMap.BilinForm (ZMod q) V) (L : V →ₗ[ZMod q] ZMod q) (x v : V) (t : ZMod q) :
    height B L (x+t • v)=height B L x+t*derivative B L v x+t^2*B v v := by
  simp [height,derivative,map_add,map_smul]; ring

private theorem pencil_card_map {X : Finset V} (R : V→V) (inv : Function.Involutive R)
    (hX : ∀w, R w∈X ↔ w∈X) (aff : ∀ x y : V, ∀ t : ZMod q,
      R (x+t • (y-x)) = R x+t • (R y-R x)) (x : V) :
    (pencil X (R x)).card=(pencil X x).card := by
  classical
  have send (x y : V) (hy : y∈pencil X x) : R y∈pencil X (R x) := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨(hX _).mpr h1,?_⟩
    intro z hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    rw [←aff]
    exact (hX _).mpr (h2 (mem_image.mpr ⟨t,mem_univ _,rfl⟩))
  have eq : pencil X (R x)=(pencil X x).image R := by
    ext y
    constructor
    · intro hy
      exact mem_image.mpr ⟨R y,by simpa only [inv x] using send _ _ hy,inv y⟩
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact send _ _ hz
  rw [eq,card_image_of_injective _ inv.injective]

private theorem different_pencil (B : LinearMap.BilinForm (ZMod q) V) (L : V →ₗ[ZMod q] ZMod q)
    (c : ZMod q) (x y : V) (hx : height B L x=c) (hy : height B L y=c) :
    let X := univ.filter (fun z => height B L z=c)
    (pencil X x).card≠(pencil X y).card → y∈pencil X x := by
  classical
  let X := univ.filter (fun z => height B L z=c)
  let v := y-x
  let u := B v v
  let d := derivative B L v
  have xv : x+v=y := by simp [v]
  have dx : d x = -u := by
    have h := shift B L x v 1
    simp only [one_smul,xv,hx,hy,one_mul,one_pow] at h
    exact eq_neg_of_add_eq_zero_left (by dsimp [d,u]; linear_combination -h)
  change (pencil X x).card ≠ (pencil X y).card → y∈pencil X x
  by_cases iso : u=0
  · intro _
    have hyX : y∈X := mem_filter.mpr ⟨mem_univ _,hy⟩
    refine mem_filter.mpr ⟨hyX,?_⟩
    intro z hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change height B L (x+t • v)=c
    simpa only [shift,←show d x=derivative B L v x from rfl,dx,←show u=B v v from rfl,iso,neg_zero,mul_zero,add_zero] using hx
  · let coeff (z : V) := -(d z/u)
    let R (z : V) := z+coeff z • v
    have der (z : V) (t : ZMod q) : d (z+t • v)=d z+2*t*u := by dsimp [d,derivative,u]; simp [map_add,map_smul]; ring
    have move (z : V) : coeff (R z) = - coeff z := by
      dsimp only [R,coeff]
      rw [der]
      field_simp
      ring
    have inv : Function.Involutive R := fun z => by
      change (z+coeff z • v)+coeff (R z) • v=z
      have nc : coeff (R z) • v = -(coeff z • v) := (congrArg (fun k : ZMod q => k • v) (move z)).trans (neg_smul ..)
      rw [nc,add_neg_cancel_right]
    have fx (z : V) : height B L (R z)=height B L z := by
      change height B L (z+coeff z • v)=height B L z
      rw [shift]
      change _+coeff z*d z+coeff z^2*u=_
      dsimp only [coeff]
      field_simp
      ring
    have aff (z w : V) (t : ZMod q) : R (z+t • (w-z)) = R z+t • (R w-R z) := by
      have dd : d (z+t • (w-z)) = d z+t*(d w-d z) := by
        simp [d, derivative, map_add, map_sub, map_smul]; ring
      have cc : coeff (z+t • (w-z))=coeff z+t*(coeff w-coeff z) := by simp only [coeff,dd]; ring
      dsimp only [R]; rw [cc]; module
    have Rx : R x=y := by simp [R,coeff,dx,iso,xv]
    have counts := pencil_card_map (X:=X) R inv (fun z => by simp [X,fx]) aff x
    rw [Rx] at counts
    exact fun ne => (ne counts.symm).elim

private theorem nontrivial_pencil (B : LinearMap.BilinForm (ZMod q) V) (L : V →ₗ[ZMod q] ZMod q)
    (c : ZMod q) (x : V) (hx : height B L x=c) (hd : 4≤D) :
    let X := univ.filter (fun z => height B L z=c)
    ∃y∈pencil X x,y≠x := by
  classical
  let X := univ.filter (fun z => height B L z=c)
  let l := B x + B.flip x + L
  let U := l.ker
  have dim : 2*1 < finrank (ZMod q) U := by
    have h := l.finrank_range_add_finrank_ker
    have h' : finrank (ZMod q) l.range≤1 := by simpa using l.range.finrank_le
    simp only [Module.finrank_pi,Fintype.card_fin] at h
    dsimp only [U]
    omega
  obtain ⟨v,nv,hv⟩ := Erdos142QuadraticAtoms.exists_common_zero (r:=1) (fun _ => B.restrict U) dim
  have qv : B v.val v.val=0 := hv 0
  have derivative0 : derivative B L v.val x=0 := by
    simpa [derivative,l,add_comm,add_left_comm,add_assoc] using LinearMap.mem_ker.mp v.property
  have holds (t : ZMod q) : height B L (x+t • v.val)=c := by simp [shift,hx,qv,derivative0]
  have hy : x+v.val∈X := mem_filter.mpr ⟨mem_univ _,by simpa only [one_smul] using holds 1⟩
  refine ⟨x+v.val,mem_filter.mpr ⟨hy,?_⟩,?_⟩
  · intro z hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,by simpa using holds t⟩
  · intro e
    exact nv (Subtype.ext (add_left_cancel (e.trans (add_zero x).symm)))

private theorem line_integer {H M k : ℕ} (hs : q^(D-1)<(H+1)^D) (hH : H<q)
    (hk : 0<k) {A : Finset ℕ} (hf : APFree k A) (x y : V) (ne : y≠x) :
    q*M*((line x y).filter (fun z => digit z∈A)).card ≤ Erdos142General.r k M*(q+M*(D*(2*H)))*q := by
  let U := Submodule.span (ZMod q) {y-x}
  have hU : finrank (ZMod q) U=1 := finrank_span_singleton (sub_ne_zero.mpr ne)
  obtain ⟨v,nv,bnd,hv⟩ := Erdos142QuadraticAtoms.short_vector U H (by simpa [hU] using hs) hH
  obtain ⟨d,he⟩ := Submodule.mem_span_singleton.mp hv
  have closed (z) (hz : z∈line x y) (t : ZMod q) : z+t • vector (q:=q) v∈line x y := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨w+t*d,mem_univ _,?_⟩
    change d • (y-x)=vector (q:=q) v at he
    rw [←he,add_smul,mul_smul,add_assoc]
  simpa only [line_card ne] using flat (M:=M) hH hk nv bnd (line x y) closed hf

/-- The two-pencil estimate on one quadratic hypersurface, in any dimension ≥4. -/
theorem integer_bound {H M k : ℕ} (B : LinearMap.BilinForm (ZMod q) V)
    (L : V →ₗ[ZMod q] ZMod q) (c : ZMod q) (hd : 4≤D) (hs : q^(D-1)<(H+1)^D)
    (hH : H<q) (hk : 0<k) {A : Finset ℕ} (hf : APFree k A) :
    let X := univ.filter (fun z => height B L z=c)
    (q-1)*M*(X.filter (fun z => digit z∈A)).card ≤
      2*Erdos142General.r k M*(q+M*(D*(2*H)))*X.card := by
  classical
  let X := univ.filter (fun z => height B L z=c)
  let a := q*M
  let b := Erdos142General.r k M*(q+M*(D*(2*H)))
  have all := reflected_count X (fun z => digit z∈A) a b (fun x y ne _ => line_integer hs hH hk hf x y ne)
    (fun z hz => nontrivial_pencil B L c z (mem_filter.mp hz).2 hd)
    (fun x hx y hy => different_pencil B L c x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  apply Nat.le_of_mul_le_mul_left (c:=q) _ (Fact.out : q.Prime).pos
  change q*((q-1)*M*(X.filter (fun z => digit z∈A)).card) ≤ q*(2*Erdos142General.r k M*(q+M*(D*(2*H)))*X.card)
  calc
    _ = (q-1)*a*(X.filter (fun z => digit z∈A)).card := by dsimp [a]; ring
    _ ≤ 2*(b*q)*X.card := all
    _ = _ := by dsimp [b]; ring

/-- Four active digits suffice for one quadratic. The constant eight is uniform in q,D,M,k. -/
theorem four_digit_bound {M k : ℕ}
    (B : Fin 1 → LinearMap.BilinForm (ZMod q) V) (L : Fin 1 → V →ₗ[ZMod q] ZMod q)
    (c : Fin 1 → ZMod q) (hd : 4≤D) (hq : (8*M)^4≤q) (hM : 0<M) (hk : 0<k)
    {A : Finset ℕ} (hf : APFree k A) :
    M*((Erdos142QuadraticAtoms.atom B L c).filter (fun x => digit x∈A)).card ≤
      8*Erdos142General.r k M*(Erdos142QuadraticAtoms.atom B L c).card := by
  have run : Erdos142QuadraticAtoms.UniformAt q D 1 k M (8*Erdos142General.r k M) := by
    clear B L c
    induction D,hd using Nat.le_induction with
    | base =>
      intro B L c A hf
      obtain ⟨H,hH,hs,cost⟩ := Erdos142QuadraticAtoms.choose_height (D:=4) (t:=1) (E:=4) (M:=M) (K:=1)
        (by decide) hM (by decide) (by decide) (by decide) (by simpa using hq)
      let X := Erdos142QuadraticAtoms.atom B L c
      have e : univ.filter (fun z => height (B 0) (L 0) z=c 0)=X := by
        ext z
        simp only [X,Erdos142QuadraticAtoms.atom,Finset.mem_filter,Finset.mem_univ,true_and,
          Erdos142QuadraticAtoms.InAtom,height,Fin.forall_fin_one]
        exact ⟨fun hz => (mem_filter.mp hz).2,fun hz => mem_filter.mpr ⟨mem_univ _,hz⟩⟩
      have h := integer_bound (M:=M) (B 0) (L 0) (c 0) (by decide) hs hH hk hf
      change (q-1)*M*((univ.filter (fun z => height (B 0) (L 0) z=c 0)).filter (fun z => digit z∈A)).card ≤ _ at h
      rw [e] at h
      have qp := (Fact.out : q.Prime).two_le
      have bnd : q+M*(4*(2*H))≤4*(q-1) := by nlinarith only [cost, show q≤2*(q-1) by omega]
      apply Nat.le_of_mul_le_mul_left (c:=q-1) _ (by omega)
      calc
        _ = (q-1)*M*(X.filter (fun z => digit z∈A)).card := by rw [Nat.mul_assoc]
        _ ≤ _ := h
        _ ≤ 2*Erdos142General.r k M*(4*(q-1))*X.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bnd)
        _ = _ := by dsimp [X]; ring
    | succ n hn ih => exact Erdos142QuadraticAtoms.uniform_succ ih
  exact run B L c A hf

/-- Relative Szemerédi for one unrestricted quadratic in the sharp range D≥4. -/
theorem relative_szemeredi (k : ℕ) (hk : 3≤k) (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ (q D : ℕ) [Fact q.Prime], 4≤D → N≤q^D →
      ∀ (B : Fin 1 → LinearMap.BilinForm (ZMod q) (Fin D → ZMod q))
        (L : Fin 1 → (Fin D → ZMod q) →ₗ[ZMod q] ZMod q) (c : Fin 1 → ZMod q) (A : Finset ℕ), APFree k A →
        (((Erdos142QuadraticAtoms.atom B L c).filter (fun x => digit x∈A)).card:ℝ) ≤
          ε*((Erdos142QuadraticAtoms.atom B L c).card:ℝ) := by
  let M := ack (4*k+1) (k+⌈1/(ε/8)⌉₊)
  let Q := (8*M)^4
  let C := (Q+1)^3
  have hM : 0<M := ack_pos _ _
  have hC : 0<(C:ℝ) := by dsimp [C]; positivity
  refine ⟨ack (4*k+1) (k+⌈1/(ε/C)⌉₊),?_⟩
  intro q D hp hd hn B L c A hf
  let X := Erdos142QuadraticAtoms.atom B L c
  let E := X.filter (fun x => digit x∈A)
  change (E.card:ℝ) ≤ ε*(X.card:ℝ)
  by_cases big : Q≤q
  · have h := four_digit_bound B L c hd big hM (by omega : 0<k) hf
    have hs : (M:ℝ)*(E.card:ℝ) ≤ 8*(Erdos142General.r k M:ℝ)*(X.card:ℝ) := by exact_mod_cast h
    have hr := density_lt_of_ack hk (show 0<ε/8 by positivity) (N:=M) le_rfl
    apply le_of_mul_le_mul_left (a:=(M:ℝ)) _ (by exact_mod_cast hM)
    nlinarith only [hs,mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg (α:=ℝ) X.card)]
  · by_cases ne : X.Nonempty
    · have mass := Erdos142QuadraticAtoms.atom_mass B L c ne
      have qq := (Fact.out : Nat.Prime q).two_le
      have scale : q^D ≤ C*X.card := calc
        q^D ≤ (q-1)*q^D := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ _ := mass
        _ ≤ C*X.card := Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by omega : q≤Q+1) _))
      have hr := density_lt_of_ack hk (div_pos hε hC) hn
      have amb := Erdos142QuadraticAtoms.ambient_bound X hf
      have hE : (E.card:ℝ)<ε/C*((q^D:ℕ):ℝ) :=
        (show _≤(Erdos142General.r k (q^D):ℝ) by exact_mod_cast amb).trans_lt hr
      have hs : ((q^D:ℕ):ℝ) ≤ (C:ℝ)*(X.card:ℝ) := by exact_mod_cast scale
      calc
        _ ≤ _ := hE.le
        _ ≤ ε/C*((C:ℝ)*(X.card:ℝ)) := mul_le_mul_of_nonneg_left hs (div_nonneg hε.le hC.le)
        _ = _ := by field_simp
    · simp [E,not_nonempty_iff_eq_empty.mp ne]

private theorem center_or_radical (B : LinearMap.BilinForm (ZMod q) V) (L : V →ₗ[ZMod q] ZMod q) :
    (∃ o : V, ∀z : V, derivative B L z o=0) ∨
      ∃ v : V, L v≠0 ∧ ∀z : V, B v z+B z v=0 := by
  classical
  let T := B+B.flip
  have symm (x y : V) : T x y=T y x := by simp [T,add_comm]
  by_cases h : L∈T.range
  · obtain ⟨a,ha⟩ := h
    left
    refine ⟨-a,fun z => ?_⟩
    have e := congrArg (fun l : V →ₗ[ZMod q] ZMod q => l z) ha
    change B a z+B z a=L z at e
    simp [derivative,map_neg]
    linear_combination -e
  · right
    have sub : T.range ≤ T.ker.dualAnnihilator := by
      intro l hl
      obtain ⟨a,rfl⟩ := hl
      rw [Submodule.mem_dualAnnihilator]
      intro v hv
      rw [symm,LinearMap.mem_ker.mp hv]
      rfl
    have dims := Subspace.finrank_add_finrank_dualAnnihilator_eq T.ker
    have rank := T.finrank_range_add_finrank_ker
    have eq := Submodule.eq_of_le_of_finrank_eq sub (Nat.add_left_cancel ((Nat.add_comm ..).trans (rank.trans dims.symm)))
    rw [eq,Submodule.mem_dualAnnihilator] at h
    push Not at h
    obtain ⟨v,hv,hn⟩ := h
    exact ⟨v,hn,fun z => congrArg (fun l : V →ₗ[ZMod q] ZMod q => l z) (LinearMap.mem_ker.mp hv)⟩

private theorem radial_transitive (B : LinearMap.BilinForm (ZMod q) V) (L : V →ₗ[ZMod q] ZMod q)
    (c : ZMod q) (x y v : V) (hx : height B L x=c) (hy : height B L y=c)
    (h2 : (2:ZMod q)≠0) (nv : L v≠0) (rad : ∀z : V, B v z+B z v=0) :
    let X := univ.filter (fun z => height B L z=c)
    (pencil X x).card=(pencil X y).card := by
  classical
  let X := univ.filter (fun z => height B L z=c)
  have qv : B v v=0 := (mul_eq_zero.mp (show 2*B v v=0 by linear_combination rad v)).resolve_left h2
  have translates (z : V) (t : ZMod q) : height B L (z+t • v)=height B L z+t*L v := by
    have e : derivative B L v z=L v := by dsimp [derivative]; linear_combination rad z
    simp [shift,e,qv]
  let w := x+y
  let g (z : V) := (height B L z-height B L (w-z))/L v
  let R (z : V) := w-z+g z • v
  have fR (z : V) : height B L (R z)=height B L z := by dsimp only [R]; rw [translates]; dsimp [g]; field_simp; ring
  have back (z : V) : w-R z=z+(-g z) • v := by dsimp [R]; module
  have gR (z : V) : g (R z)=g z := by
    change (height B L (R z)-height B L (w-R z))/L v=g z
    rw [fR,back,translates]
    field_simp
    ring
  have inv : Function.Involutive R := fun z => by
    change w-R z+g (R z) • v=z
    rw [back,gR,neg_smul,add_assoc,neg_add_cancel,add_zero]
  have aff (z u : V) (t : ZMod q) : R (z+t • (u-z))=R z+t • (R u-R z) := by
    have gg : g (z+t • (u-z))=g z+t*(g u-g z) := by simp [g,height,map_add,map_sub,map_smul]; ring
    dsimp only [R]; rw [gg]; module
  have Rx : R x=y := by simp [R,g,w,hx,hy]
  have counts := pencil_card_map (X:=X) R inv (fun z => by simp [X,fR]) aff x
  rw [Rx] at counts
  exact counts.symm

private theorem pencil_equal_of_nonisotropic (B : LinearMap.BilinForm (ZMod q) V)
    (L : V →ₗ[ZMod q] ZMod q) (c : ZMod q) {x y : V} (hx : height B L x=c) (hy : height B L y=c)
    (h2 : (2:ZMod q)≠0) (ne : B (y-x) (y-x)≠0) :
    let X := univ.filter (fun z => height B L z=c)
    (pencil X x).card=(pencil X y).card := by
  classical
  by_contra no
  have mem := different_pencil B L c x y hx hy no
  have point : x+(2:ZMod q) • (y-x)∈line x y := mem_image.mpr ⟨2,mem_univ _,rfl⟩
  have h := (mem_filter.mp ((mem_filter.mp mem).2 point)).2
  change height B L (x+(2:ZMod q) • (y-x))=c at h
  have f := shift B L x (y-x) 1
  simp only [one_smul,one_mul,one_pow,add_sub_cancel,hy,hx] at f
  rw [shift,hx] at h
  apply ne
  exact (mul_eq_zero.mp (show 2*B (y-x) (y-x)=0 by linear_combination h+2*f)).resolve_left h2

/-- In odd characteristic, every quadratic level is either covered by one pencil through a
stationary point, or all its points have the same pencil cardinality. -/
private theorem cone_or_regular (B : LinearMap.BilinForm (ZMod q) V) (L : V →ₗ[ZMod q] ZMod q)
    (c : ZMod q) (h2 : (2:ZMod q)≠0) :
    let X := univ.filter (fun z => height B L z=c)
    (∃ o∈X, pencil X o=X) ∨ ∀x∈X,∀y∈X,(pencil X x).card=(pencil X y).card := by
  classical
  let X := univ.filter (fun z => height B L z=c)
  rcases center_or_radical B L with ⟨o,ho⟩ | ⟨v,nv,rad⟩
  swap
  · right
    exact fun x hx y hy => radial_transitive B L c x y v (mem_filter.mp hx).2 (mem_filter.mp hy).2 h2 nv rad
  have centered (z : V) : height B L z=height B L o+B (z-o) (z-o) := by
    have h := shift B L o (z-o) 1
    simpa [ho] using h
  by_cases cone : height B L o=c
  · left
    have om : o∈X := mem_filter.mpr ⟨mem_univ _,cone⟩
    refine ⟨o,om,Finset.Subset.antisymm (filter_subset ..) ?_⟩
    intro z hz
    have h := centered z
    have iso : B (z-o) (z-o)=0 := by rw [(mem_filter.mp hz).2,cone] at h; exact add_left_cancel ((add_zero c).trans h) |>.symm
    refine mem_filter.mpr ⟨hz,?_⟩
    intro w hw
    obtain ⟨t,_,rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_univ _,by simp only [shift,ho,iso,cone,mul_zero,add_zero]⟩
  · right
    intro x hx y hy
    let J (z : V) := o+o-z
    have negv (z : V) : J z-o= -(z-o) := by dsimp [J]; abel
    have fJ (z : V) : height B L (J z)=height B L z := by
      rw [centered (J z),negv,centered z]; simp only [map_neg,LinearMap.neg_apply,neg_neg]
    have inv : Function.Involutive J := fun z => by dsimp [J]; abel
    have aff (z u : V) (t : ZMod q) : J (z+t • (u-z))=J z+t • (J u-J z) := by dsimp [J]; module
    have jsize := pencil_card_map (X:=X) J inv (fun z => by simp [X,fJ]) aff x
    have fx := (mem_filter.mp hx).2
    have fy := (mem_filter.mp hy).2
    by_cases iso : B (y-x) (y-x)=0
    · have n : B (y-J x) (y-J x)≠0 := by
        intro zero
        have a := centered x
        have b := centered y
        have e : 4*(c-height B L o)=0 := by
          rw [fx] at a; rw [fy] at b
          simp only [J,map_sub,map_add,LinearMap.add_apply,LinearMap.sub_apply] at zero iso a b
          linear_combination 2*a+2*b+zero+iso
        have h4 : (4:ZMod q)≠0 := by simpa only [show (4:ZMod q)=2*2 by norm_num] using mul_ne_zero h2 h2
        exact cone (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h4)).symm
      exact jsize.symm.trans (pencil_equal_of_nonisotropic B L c ((fJ x).trans fx) fy h2 n)
    · exact pencil_equal_of_nonisotropic B L c fx fy h2 iso

/-- On every single quadratic, the one-line bound loses only the factor q/(q−1). -/
theorem sharp_integer_bound {H M k : ℕ} (B : LinearMap.BilinForm (ZMod q) V)
    (L : V →ₗ[ZMod q] ZMod q) (c : ZMod q) (hd : 4≤D) (hs : q^(D-1)<(H+1)^D)
    (hH : H<q) (h2 : (2:ZMod q)≠0) (hk : 0<k) {A : Finset ℕ} (hf : APFree k A) :
    let X := univ.filter (fun z => height B L z=c)
    (q-1)*M*(X.filter (fun z => digit z∈A)).card ≤
      Erdos142General.r k M*(q+M*(D*(2*H)))*X.card := by
  classical
  let X := univ.filter (fun z => height B L z=c)
  let a := q*M
  let b := Erdos142General.r k M*(q+M*(D*(2*H)))
  have bound (x : V) (hx : x∈X) : (q-1)*a*((pencil X x).filter (fun z => digit z∈A)).card ≤ b*q*(pencil X x).card :=
    pencil_count X _ a b (fun x y ny _ => line_integer hs hH hk hf x y ny) x
      (nontrivial_pencil B L c x (mem_filter.mp hx).2 hd)
  have all : (q-1)*a*(X.filter (fun z => digit z∈A)).card ≤ b*q*X.card := by
    rcases cone_or_regular B L c h2 with ⟨o,ho,full⟩ | equal
    · change pencil X o=X at full
      have z := bound o ho
      rwa [full] at z
    · by_cases nz : X.Nonempty
      · obtain ⟨o,ho⟩ := nz
        obtain ⟨u,hu,_⟩ := nontrivial_pencil B L c o (mem_filter.mp ho).2 hd
        exact regular_count X _ a b (pencil X o).card (card_pos.mpr ⟨u,hu⟩)
          (fun x hx => equal x hx o ho) bound
      · simp [not_nonempty_iff_eq_empty.mp nz]
  apply Nat.le_of_mul_le_mul_left (c:=q) _ (Fact.out : q.Prime).pos
  change q*((q-1)*M*(X.filter (fun z => digit z∈A)).card) ≤ q*(b*X.card)
  calc
    _ = (q-1)*a*(X.filter (fun z => digit z∈A)).card := by dsimp [a]; ring
    _ ≤ b*q*X.card := all
    _ = _ := by ring

/-- Relative occupancy on a single quadratic in the optimal digit dimension, with any
prescribed multiplicative error 1/K above the genuine integer extremal density. -/
theorem sharp_sliced {M k : ℕ} (K : ℕ)
    (B : Fin 1 → LinearMap.BilinForm (ZMod q) V) (L : Fin 1 → V →ₗ[ZMod q] ZMod q)
    (c : Fin 1 → ZMod q) (hd : 4≤D) (hq : (16*M*K)^4≤q) (hM : 0<M) (hK : 0<K) (hk : 0<k)
    {A : Finset ℕ} (hf : APFree k A) :
    K*M*((Erdos142QuadraticAtoms.atom B L c).filter (fun x => digit x∈A)).card ≤
      (K+1)*Erdos142General.r k M*(Erdos142QuadraticAtoms.atom B L c).card := by
  have size : 2*(K+1) ≤ q := by
    have self : 16*M*K ≤ (16*M*K)^4 := Nat.le_self_pow (by decide) _
    have prod := Nat.mul_le_mul_right K (show 1≤M by omega)
    nlinarith only [self, hq, prod, hK]
  have h2 : (2:ZMod q)≠0 := by
    have nd : ¬ q∣2 := fun h => (by omega : 2<q).not_ge (Nat.le_of_dvd (by decide) h)
    simpa only [←ZMod.natCast_eq_zero_iff, Nat.cast_ofNat] using nd
  have run : Erdos142QuadraticAtoms.UniformAt q D 1 k (K*M) ((K+1)*Erdos142General.r k M) := by
    clear B L c
    induction D,hd using Nat.le_induction with
    | base =>
      obtain ⟨H,hH,hs,cost⟩ := Erdos142QuadraticAtoms.choose_height (D:=4) (t:=1) (E:=4) (M:=M) (K:=2*K)
        (by decide) hM (by omega) (by decide) (by decide) (by convert hq using 2; ring)
      intro B L c A hf
      let X := Erdos142QuadraticAtoms.atom B L c
      have e : univ.filter (fun z => height (B 0) (L 0) z=c 0)=X := by
        ext z
        simp only [X,Erdos142QuadraticAtoms.atom,Finset.mem_filter,Finset.mem_univ,true_and,
          Erdos142QuadraticAtoms.InAtom,height,Fin.forall_fin_one]
        exact ⟨fun hz => (mem_filter.mp hz).2,fun hz => mem_filter.mpr ⟨mem_univ _,hz⟩⟩
      have h := sharp_integer_bound (M:=M) (B 0) (L 0) (c 0) (by decide) hs hH h2 hk hf
      change (q-1)*M*((univ.filter (fun z => height (B 0) (L 0) z=c 0)).filter (fun z => digit z∈A)).card ≤ _ at h
      rw [e] at h
      have coeff : K*(q+M*(4*(2*H)))≤(K+1)*(q-1) := by
        have eq : q-1+1=q := by omega
        nlinarith only [cost,size,congrArg (fun n : ℕ => (K+1)*n) eq,eq]
      apply Nat.le_of_mul_le_mul_left (c:=q-1) _ (by omega)
      calc
        _ = K*((q-1)*M*(X.filter (fun z => digit z∈A)).card) := by ac_rfl
        _ ≤ K*(Erdos142General.r k M*(q+M*(4*(2*H)))*X.card) := Nat.mul_le_mul_left _ h
        _ = (K*(q+M*(4*(2*H))))*(Erdos142General.r k M*X.card) := by ac_rfl
        _ ≤ ((K+1)*(q-1))*(Erdos142General.r k M*X.card) := Nat.mul_le_mul_right _ coeff
        _ = _ := by dsimp [X]; ac_rfl
    | succ n hn ih => exact Erdos142QuadraticAtoms.uniform_succ ih
  exact run B L c A hf

end Erdos142QuadraticPencils
