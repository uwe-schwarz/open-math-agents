import Erdos142CircularSeams
import Erdos142SumsetModel

/-! # Preserving all height coordinates on specified projected directions -/

namespace Erdos142MultiHeight
open Finset Erdos142General
open scoped Classical

/-- The original sites having a given residue, without identifying their heights. -/
noncomputable def fiber (d : ℕ) (A : Finset ℕ) (z : ZMod d) : Finset ℕ := by
  classical
  exact A.filter (fun x=>(x:ZMod d)=z)

/-- The ordinary nonnegative absolute second difference. -/
def defect (x y z : ℕ) := (x+z-2*y)+(2*y-(x+z))

/-- A cyclic cap condition tested on the chosen projected directions. -/
def DirectionFree (k d p : ℕ) (E : Finset (ZMod d)) (A : Finset ℕ) : Prop :=
  ∀ a : ZMod (d*p), ∀ h : ℕ, h<d*p → (h:ZMod d)∈E →
    (∀ j<k, ∃ x∈A,(x:ZMod (d*p))=a+((j*h:ℕ):ZMod (d*p))) → h=0

/-- An ordinary cap stays cyclically free on the indicated directions if
each consecutive midpoint equality on those directions lifts to the integers. -/
theorem of_rect {k d p : ℕ} (hk : 3≤k) {A : Finset ℕ} (af : APFree k A)
    {E : Finset (ZMod d)}
    (rect : ∀ {x y z : ℕ} {s : ZMod d}, x∈A → y∈A → z∈A → s∈E →
      (x:ZMod d)=y-s → (z:ZMod d)=y+s →
      (x:ZMod (d*p))+z=2*y → x+z=2*y) : DirectionFree k d p E A := by
  by_cases pos : 0<d*p
  swap
  · intro a h short; omega
  intro a h short step hit
  let π : ZMod (d*p) →+* ZMod d := ZMod.castHom (dvd_mul_right d p) _
  have pre (j : ℕ) : ∃ x : ℕ, j<k → x∈A ∧ (x:ZMod (d*p))=a+((j*h:ℕ):ZMod (d*p)) := by
    by_cases jsmall : j<k
    · obtain ⟨x,xt,eq⟩ := hit j jsmall
      exact ⟨x,fun _=>⟨xt,eq⟩⟩
    · exact ⟨0,fun hj=>(jsmall hj).elim⟩
  choose x hx using pre
  have proj (j : ℕ) (hj : j<k) : (x j:ZMod d)=π a+(j:ZMod d)*(h:ZMod d) := by
    simpa using congrArg π (hx j hj).2
  have flat := Erdos142SumsetModel.first_equal (by omega : 2≤k) af x
    (fun j hj=>(hx j hj).1) (by
      intro j hj
      apply rect (hx j (by omega)).1 (hx (j+1) (by omega)).1 (hx (j+2) hj).1 step
      · rw [proj j (by omega),proj (j+1) (by omega)]; push_cast; ring
      · rw [proj (j+2) hj,proj (j+1) (by omega)]; push_cast; ring
      · rw [(hx j (by omega)).2,(hx (j+2) hj).2,(hx (j+1) (by omega)).2]
        push_cast; ring)
  have e₀ := (hx 0 (by omega)).2
  have e₁ := (hx 1 (by omega)).2
  rw [←flat] at e₁
  have zero : (h:ZMod (d*p))=0 := by simpa using e₁.symm.trans e₀
  simpa only [ZMod.val_natCast_of_lt short,ZMod.val_zero] using congrArg ZMod.val zero

/-- For an arbitrary set of candidate height periods, one period handles all
the selected projected directions at the stated total deletion cost. If zero
is selected this also makes every individual fiber a cyclic cap. -/
theorem period_choice {k d N K : ℕ} (hk : 3≤k) (hd : 0<d)
    {A W : Finset ℕ} (fit : A⊆range N) (af : APFree k A) (hw : W.Nonempty)
    (room : ∀p∈W,0<p ∧ N≤d*p) (bound : ∀z, (fiber d A z).card≤K)
    (E : Finset (ZMod d)) :
    ∃p∈W, ∃T⊆A, W.card*(A.card-T.card) ≤ A.card*E.card*K^2 ∧ DirectionFree k d p E T := by
  classical
  let row := fiber d A
  let choices (ys : ℕ×ZMod d) := row ((ys.1:ZMod d)-ys.2) ×ˢ row ((ys.1:ZMod d)+ys.2)
  let candidates := (A×ˢE).biUnion (fun ys=>(choices ys).image (fun xz=>(ys,xz)))
  let color (w : (ℕ×ZMod d)×(ℕ×ℕ)) := defect w.2.1 w.1.1 w.2.2/d
  let hits (p : ℕ) := candidates.filter (fun w=>color w=p)
  have count : candidates.card≤A.card*E.card*K^2 := by
    calc
      _ ≤ ∑ ys∈A×ˢE, ((choices ys).image (fun xz=>(ys,xz))).card := card_biUnion_le
      _ ≤ ∑ _ys∈A×ˢE, K^2 := sum_le_sum (fun ys _=>by
        apply card_image_le.trans
        rw [show (choices ys).card=_ from card_product ..,sq]
        exact Nat.mul_le_mul (bound _) (bound _))
      _ = _ := by simp
  obtain ⟨p,hp,least⟩ := W.exists_min_image (fun p=>(hits p).card) hw
  have avg : W.card*(hits p).card ≤ A.card*E.card*K^2 := by
    calc
      _ = ∑ _∈W,(hits p).card := by simp
      _ ≤ ∑ v∈W,(hits v).card := sum_le_sum (fun v hv=>least v hv)
      _ = (candidates.filter (fun w=>color w∈W)).card := sum_card_fiberwise_eq_card_filter ..
      _ ≤ candidates.card := card_filter_le ..
      _ ≤ _ := count
  let gone := (hits p).image (fun w=>w.1.1)
  let T := A\gone
  have sub : T⊆A := sdiff_subset
  have erased : A.card-T.card≤(hits p).card := by
    have := card_sdiff_add_card_inter A gone
    have := card_le_card (inter_subset_right (s₁:=A) (s₂:=gone))
    have bound : gone.card≤(hits p).card := card_image_le
    change A.card-(A\gone).card≤_
    omega
  refine ⟨p,hp,T,sub,(Nat.mul_le_mul_left W.card erased).trans avg,?_⟩
  obtain ⟨posp,space⟩ := room p hp
  have pos := Nat.mul_pos hd posp
  have rect {x y z : ℕ} {s : ZMod d} (xt : x∈T) (yt : y∈T) (zt : z∈T)
      (se : s∈E) (cx : (x:ZMod d)=y-s) (cz : (z:ZMod d)=y+s)
      (modular : (x:ZMod (d*p))+z=2*y) : x+z=2*y := by
    have raw := Erdos142CircularSeams.raw pos ((mem_range.mp (fit (sub xt))).trans_le space)
      ((mem_range.mp (fit (sub yt))).trans_le space) ((mem_range.mp (fit (sub zt))).trans_le space) modular
    by_contra notOrdinary
    have exact_def : defect x y z=d*p := by
      dsimp [defect]
      rcases raw with eq|eq|eq <;> omega
    have cand : ((y,s),(x,z))∈candidates := by
      apply mem_biUnion.mpr
      refine ⟨(y,s),mem_product.mpr ⟨sub yt,se⟩,mem_image_of_mem _ ?_⟩
      exact mem_product.mpr ⟨mem_filter.mpr ⟨sub xt,cx⟩,mem_filter.mpr ⟨sub zt,cz⟩⟩
    apply (mem_sdiff.mp yt).2
    apply mem_image.mpr
    refine ⟨((y,s),(x,z)),mem_filter.mpr ⟨cand,?_⟩,rfl⟩
    change defect x y z/d=p
    rw [exact_def,Nat.mul_div_cancel_left _ hd]
  exact of_rect hk (fun a h seq=>af a h (fun i hi=>sub (seq i hi))) rect

end Erdos142MultiHeight
