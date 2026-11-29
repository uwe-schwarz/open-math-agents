import Erdos142ShapeSpectrum
import Erdos142ChartShapes

/-! A single large source suffices to restrict a template that preserves
progression-freeness for every nonzero affine placement of that source. -/
noncomputable section
namespace Erdos142AffineTemplates
open Finset Erdos142General Erdos142ShapeSpectrum Erdos142ChartShapes
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

/-- Ratios not represented by a pair of distinct anchors and a third
point of the source. -/
def missing (S : Finset (ZMod p)) := univ.filter (fun l=>extensions S (anchors S) l=0)

theorem missing_size (S : Finset (ZMod p)) :
    (missing S).card*(Erdos142AffineComparison.density S)^2*(S.card*(S.card-1):ℕ)≤(p:ℝ)*S.card := by
  simpa using deficient_shapes S (missing S) (δ:=1) (by norm_num) (fun l hl=>by
    simp [(mem_filter.mp hl).2])

/-- If a ratio is represented, every ordered triple with this ratio can
be moved into the same source by one invertible affine map. -/
theorem fit_three (S : Finset (ZMod p)) (X Y Z : ZMod p) (dif : Y-X≠0)
    (ok : (Z-X)/(Y-X)∉missing S) :
    ∃u t:ZMod p,u≠0 ∧ u*X+t∈S ∧ u*Y+t∈S ∧ u*Z+t∈S := by
  let l := (Z-X)/(Y-X)
  have ne : extensions S (anchors S) l≠0 := fun e=>ok (mem_filter.mpr ⟨mem_univ _,e⟩)
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
  obtain ⟨av,cv⟩ := mem_filter.mp hv
  obtain ⟨⟨a,b⟩,ab,ve⟩ := mem_image.mp av
  obtain ⟨aS,bS⟩ := mem_product.mp (mem_filter.mp ab).1
  have abne : a≠b := (mem_filter.mp ab).2
  subst v
  change (b-a)*l+a∈S at cv
  let u := (b-a)/(Y-X)
  have uy : u*Y+(a-u*X)=b := by dsimp [u]; field_simp; ring
  have uz : u*Z+(a-u*X)=(b-a)*l+a := by dsimp [u,l]; field_simp; ring
  refine ⟨u,a-u*X,div_ne_zero (sub_ne_zero.mpr abne.symm) dif,?_,?_,?_⟩
  · rw [show u*X+(a-u*X)=a by ring]
    exact aS
  · rw [uy]; exact bS
  · rw [uz]; exact cv

/-- Quantitative bound for an arbitrary template and one prescribed
source, assuming every nonzero affine placement produces a three-cap. -/
theorem source_bound (s t : ι→ZMod p) (nonzero : ∀i,s i≠0)
    (sep : ∀i j l,s i+s l=s j+s j→s i=s j)
    (c : ZMod p→ι) (A S : Finset (ZMod p)) {b m : ℕ} (small : m≤p)
    (mass : ∀x∈A,(A.filter (fun y=>s (c x)=s (c y))).card≤b)
    (preserves : ∀u v:ZMod p,u≠0→Folds.Free 3 (A.filter (fun x=>u*chart s t (c x) x+v∈S))) :
    m*p*A.card≤p^2*r 3 m+m^2*(A.card*b+Fintype.card ι^3*(p*(1+(missing S).card))) := by
  let read (x:ZMod p) := chart s t (c x) x
  let E := shapeLines (missing S)
  have ins (x d:ZMod p) (hit:∀j:ℕ,j<3→x+j*d∈A) :
      s (c x)=s (c (x+d)) ∨ diffs s t (c x,c (x+d),c (2*(x+d)-x)) (x,x+d)∈E := by
    by_cases zero : d=0
    · simp [zero]
    right
    let X := read x
    let Y := read (x+d)
    let Z := read (x+2*d)
    have end_eq : 2*(x+d)-x=x+2*d := by ring
    have obj : diffs s t (c x,c (x+d),c (2*(x+d)-x)) (x,x+d)=(Y-X,Z-X) := by
      change (Y-X,read (2*(x+d)-x)-X)=(Y-X,Z-X)
      rw [end_eq]
    rw [obj]
    by_cases dif : Y-X=0
    · exact mem_union_left _ (mem_image.mpr ⟨Z-X,mem_univ _,by simp [dif]⟩)
    let l := (Z-X)/(Y-X)
    by_cases miss : l∈missing S
    · exact mem_union_right _ (mem_biUnion.mpr ⟨l,miss,mem_image.mpr
        ⟨Y-X,mem_univ _,Prod.ext rfl (div_mul_cancel₀ (Z-X) dif)⟩⟩)
    obtain ⟨u,v,nz,one,two,three⟩ := fit_three S X Y Z dif miss
    exfalso
    apply zero (preserves u v nz x d _)
    intro j hj
    apply mem_filter.mpr ⟨hit _ hj,?_⟩
    interval_cases j <;> simpa [X,Y,Z,read] using (by first | exact one | exact two | exact three)
  have h := size_bound s t nonzero sep c A E (by decide : 2≤3) small mass ins
  exact h.trans (by gcongr; exact shape_size _)

end Erdos142AffineTemplates
