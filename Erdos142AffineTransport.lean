import Erdos142FoldTransfer

/-! A finite cyclic progression-free set has a uniform gap under nonzero
translations. Consequently its sufficiently accurate affine transports commute. -/
namespace Erdos142AffineTransport
open Finset Erdos142General.Folds
open scoped Classical
variable {p k : ℕ}

/-- Sites lost under a specified transport. -/
def bad (S : Finset (ZMod p)) (f : ZMod p → ZMod p) := S.filter fun x => f x∉S

/-- Every run in the direction u ends within k−1 sites. -/
theorem translation_gap {S : Finset (ZMod p)} (cap : Free k S) (u : ZMod p) (hu : u≠0) :
    S.card≤(k-1)*(bad S (·+u)).card := by
  classical
  let D := bad S (·+u)
  have cover : S⊆(range (k-1)).biUnion (fun j : ℕ => D.image fun y => y-(j:ZMod p)*u) := by
    intro x hx
    have failure : ∃ i : ℕ, x+(i:ZMod p)*u∉S := by
      by_contra! h
      exact hu (cap x u (fun j _ => h j))
    let t := Nat.find failure
    have miss : x+(t:ZMod p)*u∉S := Nat.find_spec failure
    have positive : 0<t := by
      by_contra! h
      have eqn : t=0 := by omega
      exact miss (by simpa [eqn] using hx)
    have lt : t<k := by
      by_contra! h
      apply hu (cap x u _)
      intro j hj
      exact not_not.mp (Nat.find_min failure (show j<t by omega))
    let j := t-1
    have next : j+1=t := by dsimp [j]; omega
    have inside : x+(j:ZMod p)*u∈S :=
      not_not.mp (Nat.find_min failure (show j<t by dsimp [j]; omega))
    have site : x+(j:ZMod p)*u∈D := by
      apply mem_filter.mpr ⟨inside,?_⟩
      have same : x+(j:ZMod p)*u+u=x+(t:ZMod p)*u := by
        rw [←next,Nat.cast_add,Nat.cast_one]; ring
      change x+(j:ZMod p)*u+u∉S
      rwa [same]
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_image.mpr ⟨_,site,by ring⟩⟩
  have n := card_le_card cover |>.trans card_biUnion_le
  exact n.trans <| (sum_le_sum (fun i _ => card_image_le.trans le_rfl)).trans
    (by simp [D])

theorem bad_comp (S : Finset (ZMod p)) {f g : ZMod p → ZMod p} (inj : Function.Injective f) :
    (bad S (g ∘ f)).card≤(bad S f).card+(bad S g).card := by
  classical
  let T := (bad S (g ∘ f)).filter fun x => f x∈S
  have sub : T.image f⊆bad S g := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp (mem_filter.mp hx).1).2⟩
  have bound : T.card≤(bad S g).card := by
    simpa only [card_image_of_injective _ inj] using card_le_card sub
  have cov : bad S (g ∘ f)⊆bad S f∪T := by
    intro x hx
    by_cases hit : f x∈S
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,hit⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hx).1,hit⟩)
  exact (card_le_card cov).trans ((card_union_le ..).trans (Nat.add_le_add_left bound _))

/-- Two injective transports that differ by a nonzero translation must shed
at least 1/(k−1) of the source between them. -/
theorem parallel_gap {S : Finset (ZMod p)} (cap : Free k S)
    {f g : ZMod p → ZMod p} (inj : Function.Injective g)
    (u : ZMod p) (hu : u≠0) (offset : ∀x, f x=g x+u) :
    S.card≤(k-1)*((bad S f).card+(bad S g).card) := by
  classical
  let T := (S \ (bad S f∪bad S g))
  have sub : T.image g⊆S \ bad S (·+u) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨xS,h⟩ := mem_sdiff.mp hx
    have fx : f x∈S := by
      by_contra miss
      exact h (mem_union_left _ (mem_filter.mpr ⟨xS,miss⟩))
    have gx : g x∈S := by
      by_contra miss
      exact h (mem_union_right _ (mem_filter.mpr ⟨xS,miss⟩))
    exact mem_sdiff.mpr ⟨gx,fun hh => (mem_filter.mp hh).2 (show g x+u∈S by rwa [←offset x])⟩
  have tsz : T.card≤(S \ bad S (·+u)).card := by
    simpa only [card_image_of_injective _ inj] using card_le_card sub
  have sizes := card_sdiff_add_card_eq_card (filter_subset (fun y => y+u∉S) S)
  have lost := card_le_card_sdiff_add_card (s:=S) (t:=(bad S f∪bad S g))
  have merged := card_union_le (bad S f) (bad S g)
  change S.card≤T.card+_ at lost
  change (S \ bad S (·+u)).card+(bad S (·+u)).card=S.card at sizes
  apply (translation_gap cap u hu).trans
  exact Nat.mul_le_mul_left _ (by omega)

/-- Two affine bijections of a prime field with total loss less than
|S|/(2(k−1)) commute on every point of the ambient field. -/
theorem affine_commute [Fact p.Prime] {S : Finset (ZMod p)} (cap : Free k S)
    (a b c d : ZMod p) (ha : a≠0) (hc : c≠0)
    (small : 2*(k-1)*((bad S (fun x => a*x+b)).card+(bad S (fun x => c*x+d)).card)<S.card) :
    ∀x : ZMod p, a*(c*x+d)+b=c*(a*x+b)+d := by
  let f (x : ZMod p) := a*x+b
  let g (x : ZMod p) := c*x+d
  have fi : Function.Injective f := fun _ _ h =>
    (mul_right_injective₀ ha) (add_right_cancel h)
  have gi : Function.Injective g := fun _ _ h =>
    (mul_right_injective₀ hc) (add_right_cancel h)
  let u := a*d+b-(c*b+d)
  have off (x : ZMod p) : (f ∘ g) x=(g ∘ f) x+u := by dsimp [f,g,u]; ring
  have zero : u=0 := by
    by_contra ne
    have bound := parallel_gap cap (gi.comp fi) u ne off
    have fg := bad_comp (g:=f) S gi
    have gf := bad_comp (g:=g) S fi
    have sum := Nat.mul_le_mul_left (k-1) (Nat.add_le_add fg gf)
    change 2*(k-1)*((bad S f).card+(bad S g).card)<S.card at small
    have eqn : (k-1)*((bad S g).card+(bad S f).card+((bad S f).card+(bad S g).card)) =
        2*(k-1)*((bad S f).card+(bad S g).card) := by ring
    omega
  intro x
  simpa [f,g,zero] using off x

/-- An entire family of affine maps with individual loss below
|S|/(4(k−1)) has a common fixed point. -/
theorem common_center [Fact p.Prime] {S : Finset (ZMod p)} (cap : Free k S)
    {ι : Type*} (a b : ι → ZMod p) (units : ∀i, a i≠0)
    (small : ∀i, 4*(k-1)*(bad S (fun x => a i*x+b i)).card<S.card) :
    ∃z : ZMod p, ∀i, a i*z+b i=z := by
  classical
  by_cases scales : ∀i, a i=1
  · refine ⟨0,fun i => ?_⟩
    by_cases h : b i=0
    · simp [h]
    have bound := translation_gap cap (b i) h
    have sh := small i
    simp only [scales,one_mul] at sh
    exfalso
    nlinarith only [bound,sh]
  · push Not at scales
    obtain ⟨j,hj⟩ := scales
    refine ⟨b j/(1-a j),fun i => ?_⟩
    have si := small i
    have sj := small j
    have lo : 2*(k-1)*((bad S (fun x => a i*x+b i)).card+
        (bad S (fun x => a j*x+b j)).card)<S.card := by nlinarith only [si,sj]
    have eqn := affine_commute cap (a i) (b i) (a j) (b j) (units i) (units j) lo 0
    simp only [mul_zero,zero_add] at eqn
    field_simp [sub_ne_zero.mpr (Ne.symm hj)]
    linear_combination eqn

end Erdos142AffineTransport
