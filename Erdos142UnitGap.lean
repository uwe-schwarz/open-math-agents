import Erdos142FixedDifferences
import Erdos142GeneralUpper

/-! Uniform improvement over half the interval extremum when gap one is forbidden. -/

namespace Erdos142UnitGap
open Finset Erdos142General

def Cap (A : Finset ℕ) : Prop :=
  ∀ x∈A, ∀ y∈A, ∀ z∈A, x+z=2*y → x=y

def Gap (A : Finset ℕ) : Prop := ∀x∈A,x+1∉A

theorem of_free {A : Finset ℕ} (h : APFree 3 A) : Cap A := by
  intro x hx y hy z hz e
  have inc (a b c : ℕ) (ha : a∈A) (hb : b∈A) (hc : c∈A) (l : a≤b)
      (eq : a+c=2*b) : a=b := by
    have run : ∀ j<3,a+j*(b-a)∈A := by
      intro j hj
      interval_cases j
      · simpa using ha
      · rw [one_mul,show a+(b-a)=b by omega]
        exact hb
      · rw [show a+2*(b-a)=c by omega]
        exact hc
    have := h a (b-a) run
    omega
  rcases le_total x y with l|l
  · exact inc x y z hx hy hz l e
  · have := inc z y x hz hy hx (by omega) (by omega)
    omega

theorem free_of_cap {A : Finset ℕ} (h : Cap A) : APFree 3 A := by
  intro x d hit
  have a := hit 0 (by decide)
  have b := hit 1 (by decide)
  have c := hit 2 (by decide)
  simp only [zero_mul,one_mul,add_zero] at a b
  have := h _ a _ b _ c (by omega)
  omega

noncomputable def b (N : ℕ) : ℕ := by
  classical
  exact ((range N).powerset.filter (fun A => Cap A ∧ Gap A)).sup Finset.card

private theorem le_b {N : ℕ} {A : Finset ℕ} (sub : A⊆range N) (cap : Cap A) (gap : Gap A) :
    A.card≤b N := by
  classical
  exact le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr sub,cap,gap⟩)

def pairs (A : Finset ℕ) (d : ℕ) := A.filter (fun x => x+d∈A)
def covered (A : Finset ℕ) (d : ℕ) := pairs A d ∪ (pairs A d).image (·+d)

private theorem touching {A : Finset ℕ} (cap : Cap A) {d : ℕ} (hd : 0<d) {a e : ℕ}
    (ha : a∈pairs A d) (he : e∈pairs A d) : a+d≠e ∧ e+d≠a := by
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨he,he'⟩ := mem_filter.mp he
  constructor
  · intro h
    have := cap _ ha _ he _ he' (by omega)
    omega
  · intro h
    have := cap _ he _ ha _ ha' (by omega)
    omega

theorem covered_iff {A : Finset ℕ} {d x : ℕ} :
    x∈covered A d ↔ ∃ c∈pairs A d,x=c ∨ x=c+d := by
  constructor
  · intro h
    rcases mem_union.mp h with e|e
    · exact ⟨x,e,Or.inl rfl⟩
    · obtain ⟨c,hc,rfl⟩ := mem_image.mp e
      exact ⟨c,hc,Or.inr rfl⟩
  · rintro ⟨c,hc,rfl|rfl⟩
    · exact mem_union_left _ hc
    · exact mem_union_right _ (mem_image_of_mem _ hc)

theorem covered_sub (A : Finset ℕ) (d : ℕ) : covered A d ⊆ A := by
  intro x hx
  obtain ⟨c,hc,rfl|rfl⟩ := covered_iff.mp hx
  · exact (mem_filter.mp hc).1
  · exact (mem_filter.mp hc).2

theorem covered_card {A : Finset ℕ} (cap : Cap A) {d : ℕ} (hd : 0<d) :
    (covered A d).card=2*(pairs A d).card := by
  have dis : Disjoint (pairs A d) ((pairs A d).image (·+d)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact (touching cap hd ha hx).1 rfl
  rw [covered,card_union_of_disjoint dis,card_image_of_injective _ (add_left_injective d)]
  omega

private theorem edge_charge {A S X : Finset ℕ} {d : ℕ} (hd : 0<d) (cap : Cap A)
    (sub : S⊆pairs A d) (hit : ∀c∈S,c∈X ∨ c+d∈X) : S.card≤X.card := by
  classical
  let f (c : ℕ) := if c∈X then c else c+d
  have inj : Set.InjOn f (↑S) := by
    intro x hx y hy e
    have edges := touching cap hd (sub hx) (sub hy)
    dsimp [f] at e
    split at e <;> split at e <;> omega
  rw [←card_image_of_injOn inj]
  apply card_le_card
  intro x hx
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
  dsimp [f]
  split_ifs with h
  · exact h
  · exact (hit c hc).resolve_left h

theorem delete_pairs {A P : Finset ℕ} (cap : Cap A) {d : ℕ} (hd : 0<d) :
    (pairs A d).card≤(pairs P d).card+(A\P).card := by
  have charged : ((pairs A d)\(pairs P d)).card≤(A\P).card := by
    apply edge_charge hd cap sdiff_subset
    intro c hc
    obtain ⟨hA,hP⟩ := mem_sdiff.mp hc
    obtain ⟨h1,h2⟩ := mem_filter.mp hA
    by_cases h : c∈P
    · exact Or.inr (mem_sdiff.mpr ⟨h2,fun hh => hP (mem_filter.mpr ⟨h,hh⟩)⟩)
    · exact Or.inl (mem_sdiff.mpr ⟨h1,h⟩)
  have e := card_le_card_sdiff_add_card (s:=pairs A d) (t:=pairs P d)
  omega

private theorem missing {A : Finset ℕ} (cap : Cap A) :
    let C := pairs A 1
    let P := covered A 1
    (C\covered C 3).card ≤ (P\covered P 3).card := by
  dsimp only
  apply edge_charge (d:=1) (by decide) cap sdiff_subset
  intro c h
  obtain ⟨hc,isolated⟩ := mem_sdiff.mp h
  have c0 : c∈covered A 1 := covered_iff.mpr ⟨c,hc,Or.inl rfl⟩
  have c1 : c+1∈covered A 1 := covered_iff.mpr ⟨c,hc,Or.inr rfl⟩
  by_cases bx : c∈covered (covered A 1) 3
  · right
    apply mem_sdiff.mpr
    refine ⟨c1,?_⟩
    intro by'
    have separate (j : ℕ) (hj : j∈pairs A 1) :
        j+2≠c ∧ c+2≠j ∧ j+3≠c ∧ c+3≠j := by
      obtain ⟨a,b'⟩ := mem_filter.mp hc
      obtain ⟨e,f⟩ := mem_filter.mp hj
      refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
      · have := cap _ e _ f _ a (by omega); omega
      · have := cap _ a _ b' _ e (by omega); omega
      · exact isolated (covered_iff.mpr ⟨j,mem_filter.mpr ⟨hj,h ▸ hc⟩,Or.inr h.symm⟩)
      · exact isolated (covered_iff.mpr ⟨c,mem_filter.mpr ⟨hc,h ▸ hj⟩,Or.inl rfl⟩)
    have neighbor (x) (hx : x∈covered (covered A 1) 3) :
        ∃ j∈pairs A 1, j+3=x ∨ j+4=x ∨ x+3=j ∨ x+2=j := by
      obtain ⟨w,hw,hx⟩ := covered_iff.mp hx
      obtain ⟨hw,hw'⟩ := mem_filter.mp hw
      rcases hx with rfl|rfl
      · obtain ⟨j,hj,eq⟩ := covered_iff.mp hw'
        exact ⟨j,hj,by omega⟩
      · obtain ⟨j,hj,eq⟩ := covered_iff.mp hw
        exact ⟨j,hj,by omega⟩
    obtain ⟨l,hl,el⟩ := neighbor c bx
    obtain ⟨r,hr,er⟩ := neighbor (c+1) by'
    have sl := separate l hl
    have sr := separate r hr
    have el' : l+4=c := by omega
    have er' : c+4=r := by omega
    have := cap _ (mem_filter.mp hl).1 _ (mem_filter.mp hc).1 _ (mem_filter.mp hr).1 (by omega)
    omega
  · exact Or.inl (mem_sdiff.mpr ⟨c0,bx⟩)

/-- Simultaneous almost-perfect matchings at gaps 1 and 3 force complete
four-point blocks. The losses are measured by their unmatched vertices. -/
theorem four_blocks {A : Finset ℕ} (cap : Cap A) :
    A.card ≤ 4*(pairs (pairs A 1) 3).card + 3*(A\covered A 1).card +
      2*(A\covered A 3).card := by
  let C := pairs A 1
  let P := covered A 1
  have cv : Cap C := fun _ hx _ hy _ hz eq => cap _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 _ (mem_filter.mp hz).1 eq
  have pv : Cap P := fun _ hx _ hy _ hz eq => cap _ (covered_sub A 1 hx) _ (covered_sub A 1 hy) _ (covered_sub A 1 hz) eq
  have h := missing cap
  change (C\covered C 3).card≤(P\covered P 3).card at h
  have de := delete_pairs (P:=P) cap (d:=3) (by decide)
  have sz (S : Finset ℕ) (hs : Cap S) (d : ℕ) (hd : 0<d) :
      (S\covered S d).card+2*(pairs S d).card=S.card := by
    rw [card_sdiff_of_subset (covered_sub ..),←covered_card hs hd]
    exact Nat.sub_add_cancel (card_le_card (covered_sub ..))
  have ca := sz A cap 1 (by decide)
  have cb := sz A cap 3 (by decide)
  have cc := sz C cv 3 (by decide)
  have cd := sz P pv 3 (by decide)
  change (A\P).card+2*C.card=A.card at ca
  have ps : P.card=2*C.card := covered_card cap (by decide : 0<1)
  change A.card≤4*(pairs C 3).card+3*(A\P).card+2*(A\covered A 3).card
  omega


private def motif : Finset ℕ := {0,1,3,4}

private theorem motif_hit {A : Finset ℕ} {x : ℕ} (hx : x∈pairs (pairs A 1) 3)
    {a : ℕ} (ha : a∈motif) : x+a∈A := by
  obtain ⟨l,r⟩ := mem_filter.mp hx
  obtain ⟨ll,lr⟩ := mem_filter.mp l
  obtain ⟨rl,rr⟩ := mem_filter.mp r
  simp only [motif,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · simpa using ll
  · exact lr
  · exact rl
  · simpa only [Nat.add_assoc] using rr

private theorem jump_table : ∀ i : Fin 8, ∃ a b c : Fin 5,
    a.val∈motif ∧ b.val∈motif ∧ c.val∈motif ∧ a≠b ∧ a.val+c.val+(i.val+1)=2*b.val := by decide

private theorem offset_table : ∀ i : Fin 17, ∃ a b c : Fin 5,
    a.val∈motif ∧ b.val∈motif ∧ c.val∈motif ∧ a.val+c.val+i.val=2*b.val+8 := by decide

private theorem apart {A : Finset ℕ} (cap : Cap A) {x y : ℕ}
    (hx : x∈pairs (pairs A 1) 3) (hy : y∈pairs (pairs A 1) 3) :
    x=y ∨ x+9≤y ∨ y+9≤x := by
  have forward {u v : ℕ} (hu : u∈pairs (pairs A 1) 3) (hv : v∈pairs (pairs A 1) 3)
      (hlt : u<v) : u+9≤v := by
    by_contra! h
    obtain ⟨a,b,c,ha,hb,hc,ne,e⟩ := jump_table ⟨v-u-1,by omega⟩
    change a.val+c.val+(v-u-1+1)=2*b.val at e
    have eq := cap _ (motif_hit hu ha) _ (motif_hit hu hb) _ (motif_hit hv hc) (by omega)
    exact ne (Fin.ext (by omega))
  rcases lt_trichotomy x y with h|h|h
  · exact Or.inr (Or.inl (forward hx hy h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (forward hy hx h))

private theorem robust {A : Finset ℕ} (cap : Cap A) {x y z : ℕ}
    (hx : x∈pairs (pairs A 1) 3) (hy : y∈pairs (pairs A 1) 3) (hz : z∈pairs (pairs A 1) 3)
    (l : x+z≤2*y+8) (r : 2*y≤x+z+8) : x=y ∧ z=y := by
  obtain ⟨a,b,c,ha,hb,hc,eq⟩ := offset_table ⟨x+z+8-2*y,by omega⟩
  change a.val+c.val+(x+z+8-2*y)=2*b.val+8 at eq
  have e : x+a.val+(z+c.val)=2*(y+b.val) := by omega
  have hh := cap _ (motif_hit hx ha) _ (motif_hit hy hb) _ (motif_hit hz hc) e
  have ab := apart cap hx hy
  have bc := apart cap hz hy
  have := a.isLt
  have := b.isLt
  have := c.isLt
  omega

private def slots (i : ℕ) : Finset ℕ :=
  if i%4=0 then {0,3,5} else if i%4=1 then {2,4} else {1,3}

private theorem small {i a : ℕ} (h : a∈slots i) : a≤5 := by
  unfold slots at h
  split at h <;> (try split at h) <;> simp only [mem_insert,mem_singleton] at h <;> omega

private theorem slot_table : ∀ i j l : Fin 4, ∀ a b c : Fin 6,
    a.val∈slots i.val → b.val∈slots j.val → c.val∈slots l.val →
    (i.val+a.val+l.val+c.val)%4=(2*(j.val+b.val))%4 →
    a.val+c.val≤2*b.val+8 ∧ 2*b.val≤a.val+c.val+8 := by decide

private theorem slot_cap (i : ℕ) : Cap (slots i) ∧ Gap (slots i) := by
  unfold slots
  split <;> (try split) <;> constructor
  all_goals first
    | intro x hx y hy z hz eq
      simp only [mem_insert,mem_singleton] at hx hy hz
      omega
    | intro x hx hy
      simp only [mem_insert,mem_singleton] at hx hy
      omega

private def output (A : Finset ℕ) (t : ℕ) :=
  (pairs (pairs A 1) 3).biUnion (fun x => (slots (x+t)).image (fun j => x+j))

private theorem out_hit {A : Finset ℕ} {t x : ℕ} (h : x∈output A t) :
    ∃c∈pairs (pairs A 1) 3, ∃j∈slots (c+t), c+j=x := by
  obtain ⟨c,hc,e⟩ := mem_biUnion.mp h
  obtain ⟨j,hj,eq⟩ := mem_image.mp e
  exact ⟨c,hc,j,hj,eq⟩

private theorem output_good {A : Finset ℕ} (cap : Cap A) (t : ℕ) :
    Cap (output A t) ∧ Gap (output A t) := by
  constructor
  · intro x hx y hy z hz eq
    obtain ⟨i,hi,a,ha,rfl⟩ := out_hit hx
    obtain ⟨j,hj,b',hb,rfl⟩ := out_hit hy
    obtain ⟨l,hl,c,hc,rfl⟩ := out_hit hz
    have aa := small ha
    have bb := small hb
    have cc := small hc
    have hslots (r u : ℕ) (hr : u∈slots r) : u∈slots (r%4) := by simpa [slots] using hr
    have tab := slot_table ⟨(i+t)%4,by omega⟩ ⟨(j+t)%4,by omega⟩ ⟨(l+t)%4,by omega⟩
      ⟨a,by omega⟩ ⟨b',by omega⟩ ⟨c,by omega⟩ (hslots _ _ ha) (hslots _ _ hb) (hslots _ _ hc)
      (by dsimp; omega)
    change a+c≤2*b'+8 ∧ 2*b'≤a+c+8 at tab
    obtain ⟨e₁,e₂⟩ := robust cap hi hj hl (by omega) (by omega)
    subst i
    subst l
    have := (slot_cap (j+t)).1 _ ha _ hb _ hc (by omega)
    omega
  · intro x hx hy
    obtain ⟨i,hi,a,ha,rfl⟩ := out_hit hx
    obtain ⟨j,hj,c,hc,eq⟩ := out_hit hy
    have := small ha
    have := small hc
    rcases apart cap hi hj with rfl|l|l
    · exact (slot_cap (i+t)).2 a ha ((show c=a+1 by omega) ▸ hc)
    · omega
    · omega

private theorem card_slots (x : ℕ) : (∑ t∈range 4,(slots (x+t)).card)=9 := by
  simp only [sum_range_succ,sum_range_zero,zero_add,add_zero]
  have u : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  rcases u with e|e|e|e <;>
    simp [slots,show (x+1)%4=(x%4+1)%4 by omega,
      show (x+2)%4=(x%4+2)%4 by omega,show (x+3)%4=(x%4+3)%4 by omega,e]

private theorem gain {A : Finset ℕ} (cap : Cap A) {N : ℕ} (fit : A⊆range N) :
    9*(pairs (pairs A 1) 3).card≤4*b (N+2) := by
  classical
  have count (t : ℕ) : (output A t).card=∑x∈pairs (pairs A 1) 3,(slots (x+t)).card := by
    rw [output,card_biUnion]
    · exact sum_congr rfl (fun x _ => card_image_of_injective _ (add_right_injective x))
    · intro x hx y hy ne
      apply disjoint_left.mpr
      intro z hz hw
      obtain ⟨a,ha,ex⟩ := mem_image.mp hz
      obtain ⟨c,hc,ey⟩ := mem_image.mp hw
      have := small ha
      have := small hc
      have := apart cap hx hy
      omega
  have one (t : ℕ) : (output A t).card≤b (N+2) := by
    have good := output_good cap t
    refine le_b ?_ good.1 good.2
    intro x hx
    obtain ⟨c,hc,j,hj,rfl⟩ := out_hit hx
    have := mem_range.mp (fit (motif_hit hc (show 4∈motif by decide)))
    have := small hj
    exact mem_range.mpr (by omega)
  calc
    _ = ∑t∈range 4,(output A t).card := by
      simp_rw [count]
      rw [sum_comm]
      simp [card_slots,mul_comm]
    _ ≤ ∑_t∈range 4,b (N+2) := sum_le_sum (fun t _ => one t)
    _ = _ := by simp

private theorem first_gain {A : Finset ℕ} (cap : Cap A) {N : ℕ} (fit : A⊆range N) :
    A.card≤b (N+2)+(pairs A 1).card := by
  let S := A\pairs A 1
  have sz : S.card≤b (N+2) := le_b (sdiff_subset.trans (fit.trans (range_mono (by omega))))
    (fun _ hx _ hy _ hz eq => cap _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1 _ (mem_sdiff.mp hz).1 eq)
    (fun x hx hy => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩))
  have all := card_le_card_sdiff_add_card (s:=A) (t:=pairs A 1)
  change S.card≤_ at sz
  dsimp [S] at sz
  omega

private theorem thirds_gain {A : Finset ℕ} (cap : Cap A) {N : ℕ} (fit : A⊆range N) :
    2*A.card≤3*b (N+2)+(pairs A 3).card := by
  classical
  let L (i : ℕ) := A.filter (fun x => x%3=i)
  have same (i : ℕ) : pairs (L i) 3=(pairs A 3).filter (fun x => x%3=i) := by
    ext x
    simp only [pairs,L,mem_filter, Nat.add_mod_right]
    tauto
  have row (i : ℕ) : 2*(L i).card≤b (N+2)+(pairs (L i) 3).card := by
    let R := L i\pairs (L i) 3
    let S := L i ∪ R.image (·+2)
    have info {x : ℕ} (h : x∈S) :
        ∃v∈L i,x=v ∨ (x=v+2 ∧ v∈R) := by
      rcases mem_union.mp h with h|h
      · exact ⟨x,h,Or.inl rfl⟩
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        exact ⟨v,(mem_sdiff.mp hv).1,Or.inr ⟨rfl,hv⟩⟩
    have get {v} (h : v∈L i) : v∈A ∧ v%3=i := mem_filter.mp h
    have dis : Disjoint (L i) (R.image (·+2)) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      have := (get hx).2
      have := (get (mem_sdiff.mp hv).1).2
      omega
    have bound : S.card≤b (N+2) := by
      apply le_b
      · intro x hx
        obtain ⟨v,hv,eq⟩ := info hx
        have := mem_range.mp (fit (get hv).1)
        exact mem_range.mpr (by omega)
      · intro x hx y hy z hz eq
        obtain ⟨a,ha,ea⟩ := info hx
        obtain ⟨b',hb,eb⟩ := info hy
        obtain ⟨c,hc,ec⟩ := info hz
        obtain ⟨aa,ra⟩ := get ha
        obtain ⟨bb,rb⟩ := get hb
        obtain ⟨cc,rc⟩ := get hc
        have e : a+c=2*b' := by omega
        have := cap _ aa _ bb _ cc e
        omega
      · intro x hx hy
        obtain ⟨a,ha,ea⟩ := info hx
        obtain ⟨c,hc,ec⟩ := info hy
        have ra := (get ha).2
        have rc := (get hc).2
        have h : a∈R := by
          rcases ea with e|⟨e,h⟩
          · omega
          · exact h
        have e : a+3=c := by omega
        exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨ha,e ▸ hc⟩)
    have add : R.card+(pairs (L i) 3).card=(L i).card := by
      have incl : pairs (L i) 3 ⊆ L i := filter_subset ..
      dsimp only [R]
      rw [card_sdiff_of_subset incl]
      exact Nat.sub_add_cancel (card_le_card incl)
    have sz : S.card=(L i).card+R.card := by
      dsimp only [S]
      rw [card_union_of_disjoint dis,card_image_of_injective _ (add_left_injective 2)]
    omega
  have sumA (B : Finset ℕ) :
      (∑i∈range 3,(B.filter (fun x => x%3=i)).card)=B.card := by
    exact (card_eq_sum_card_fiberwise (fun (x : ℕ) (_ : x∈B) => mem_range.mpr
      (Nat.mod_lt x (by decide : 0<3)))).symm
  have h := sum_le_sum (s:=range 3) (fun i _ => row i)
  simp_rw [same] at h
  simp only [←mul_sum,L,sumA,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at h
  exact h

/-- All finite intervals satisfy this ratio bound with an extension by two sites. -/
theorem finite (N : ℕ) : 45*r 3 N ≤ 89*b (N+2) := by
  obtain ⟨A,fit,free,size⟩ := r_spec (by decide : 0<3) N
  have cap := of_free free
  have first := first_gain cap fit
  have thirds := thirds_gain cap fit
  have blocks := four_blocks cap
  have mask := gain cap fit
  have seen (d : ℕ) (hd : 0<d) : (A\covered A d).card+2*(pairs A d).card=A.card := by
    rw [card_sdiff_of_subset (covered_sub ..),←covered_card cap hd]
    exact Nat.sub_add_cancel (card_le_card (covered_sub ..))
  have one := seen 1 (by decide)
  have three := seen 3 (by decide)
  omega

private theorem b_spec (N : ℕ) : ∃S⊆range N,Cap S ∧ Gap S ∧ S.card=b N := by
  classical
  let T := (range N).powerset.filter (fun A => Cap A ∧ Gap A)
  have empty : (∅ : Finset ℕ)∈T := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ hx => (notMem_empty _ hx).elim,fun _ hx => (notMem_empty _ hx).elim⟩
  obtain ⟨B,hB,maximal⟩ := T.exists_max_image Finset.card ⟨∅,empty⟩
  obtain ⟨sub,cap,gap⟩ := mem_filter.mp hB
  exact ⟨B,mem_powerset.mp sub,cap,gap,le_antisymm (le_sup (f:=Finset.card) hB)
    (Finset.sup_le maximal)⟩

/-- A unit-gap-free cap in the original interval, with an absolute loss of
at most two sites at the boundary. In particular the asymptotic lower ratio
is at least 45/89, strictly greater than one half. -/
theorem same_interval (N : ℕ) : ∃B⊆range N, APFree 3 B ∧ Erdos142FixedDifferences.Avoid {1} B ∧
    45*r 3 N≤89*(B.card+2) := by
  obtain ⟨S,sub,cap,gap,size⟩ := b_spec (N+2)
  let B := S∩range N
  have bcap : Cap B := fun _ hx _ hy _ hz eq => cap _ (mem_inter.mp hx).1
    _ (mem_inter.mp hy).1 _ (mem_inter.mp hz).1 eq
  have small : (S\range N).card≤2 := by
    have incl : S\range N⊆Ico N (N+2) := by
      intro x hx
      obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
      exact mem_Ico.mpr ⟨by have := mt mem_range.mpr hn; omega,mem_range.mp (sub hs)⟩
    simpa using card_le_card incl
  have e := card_sdiff_add_card_inter S (range N)
  change _+B.card=S.card at e
  refine ⟨B,inter_subset_right,free_of_cap bcap,?_,?_⟩
  · intro x hx f hf hy
    rw [mem_singleton.mp hf] at hy
    exact gap x (mem_inter.mp hx).1 (mem_inter.mp hy).1
  · have := finite N
    omega

private theorem short_apart {A : Finset ℕ} (cap : Cap A) {u v}
    (hu : u∈pairs A 1) (hv : v∈pairs A 1) : u=v ∨ u+3≤v ∨ v+3≤u := by
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  by_contra! hn
  rcases hn with ⟨hd,hl,hr⟩
  have bad (x y : ℕ) (hx : x∈A) (hx' : x+1∈A) (hy : y∈A) (hy' : y+1∈A)
      (hl : x<y) (hr : y<x+3) : False := by
    by_cases h : y=x+1
    · have := cap _ hx _ hy _ hy' (by omega)
      omega
    · have := cap _ hx _ hx' _ hy (by omega)
      omega
  rcases lt_or_gt_of_ne hd with l|l
  · exact bad _ _ hu hu' hv hv' l hl
  · exact bad _ _ hv hv' hu hu' l hr

private theorem short_table : ∀ i : Fin 5, ∃ a b c : Fin 2,
    a.val+c.val+i.val=2*b.val+2 := by decide

private theorem short_robust {A : Finset ℕ} (cap : Cap A) {x y z : ℕ}
    (hx : x∈pairs A 1) (hy : y∈pairs A 1) (hz : z∈pairs A 1)
    (l : x+z≤2*y+2) (r : 2*y≤x+z+2) : x=y ∧ z=y := by
  obtain ⟨a,b,c,eq⟩ := short_table ⟨x+z+2-2*y,by omega⟩
  change a.val+c.val+(x+z+2-2*y)=2*b.val+2 at eq
  have on {m : ℕ} (hm : m∈pairs A 1) (j : Fin 2) : m+j.val∈A := by
    obtain ⟨h,h'⟩ := mem_filter.mp hm
    fin_cases j <;> simp_all
  have hh := cap _ (on hx a) _ (on hy b) _ (on hz c) (by omega)
  have := short_apart cap hx hy
  have := short_apart cap hz hy
  have := a.isLt
  have := b.isLt
  have := c.isLt
  omega

private def pairRow (C : Finset ℕ) (t c : ℕ) : Finset ℕ :=
  if (c+t)%3=0 then if c+3∈C then {0} else {0,2} else {1}

private theorem pairRow_mem {C : Finset ℕ} {t c a : ℕ} (h : a∈pairRow C t c) :
    (a=1 ∧ (c+t)%3≠0) ∨ (a=0 ∧ (c+t)%3=0) ∨
    (a=2 ∧ (c+t)%3=0 ∧ c+3∉C) := by
  unfold pairRow at h
  split at h <;> (try split at h) <;> simp_all

private theorem pairRow_card (C : Finset ℕ) (c : ℕ) :
    (∑t∈range 3,(pairRow C t c).card) = if c+3∈C then 3 else 4 := by
  have : c%3=0 ∨ c%3=1 ∨ c%3=2 := by omega
  rcases this with e|e|e <;> by_cases h : c+3∈C <;>
    simp [sum_range_succ,pairRow,e,h,show (c+1)%3=(c%3+1)%3 by omega,
      show (c+2)%3=(c%3+2)%3 by omega]

/-- The three-phase repair of every complete unit pair charges at most once for
each pair of starts at distance three. -/
theorem pair_repacking {A : Finset ℕ} (cap : Cap A) {N : ℕ} (fit : A⊆range N) :
    4*(pairs A 1).card ≤ 3*b (N+2)+(pairs (pairs A 1) 3).card := by
  classical
  let C := pairs A 1
  let S (t : ℕ) := C.biUnion (fun c => (pairRow C t c).image (fun j => c+j))
  have info (t : ℕ) {x : ℕ} (h : x∈S t) :
      ∃c∈C, ∃j∈pairRow C t c,c+j=x := by
    obtain ⟨c,hc,h⟩ := mem_biUnion.mp h
    obtain ⟨j,hj,eq⟩ := mem_image.mp h
    exact ⟨c,hc,j,hj,eq⟩
  have count (t : ℕ) : (S t).card=∑c∈C,(pairRow C t c).card := by
    dsimp only [S]
    rw [card_biUnion]
    · simp [card_image_of_injective _ (add_right_injective _)]
    · intro i hi j hj ne
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨u,hu,eq⟩ := mem_image.mp hx
      obtain ⟨v,hv,eq'⟩ := mem_image.mp hy
      have := pairRow_mem hu
      have := pairRow_mem hv
      have := short_apart cap hi hj
      omega
  have one (t : ℕ) : (S t).card≤b (N+2) := by
    apply le_b
    · intro x hx
      obtain ⟨c,hc,j,hj,rfl⟩ := info t hx
      have := mem_range.mp (fit (mem_filter.mp hc).2)
      have := pairRow_mem hj
      exact mem_range.mpr (by omega)
    · intro x hx y hy z hz eq
      obtain ⟨i,hi,a,ha,rfl⟩ := info t hx
      obtain ⟨j,hj,b',hb,rfl⟩ := info t hy
      obtain ⟨k,hk,c,hc,rfl⟩ := info t hz
      have ma := pairRow_mem ha
      have mb := pairRow_mem hb
      have mc := pairRow_mem hc
      have hh : a+c≤2*b'+2 ∧ 2*b'≤a+c+2 := by omega
      obtain ⟨eq1,eq2⟩ := short_robust cap hi hj hk (by omega) (by omega)
      omega
    · intro x hx hy
      obtain ⟨i,hi,a,ha,ea⟩ := info t hx
      obtain ⟨j,hj,c,hc,ec⟩ := info t hy
      have ma := pairRow_mem ha
      have mc := pairRow_mem hc
      have ap := short_apart cap hi hj
      have h : j=i+3 := by omega
      have a2 : a=2 := by omega
      have no : i+3∉C := (ma.resolve_left (by omega)).resolve_left (by omega) |>.2.2
      exact no (h ▸ hj)
  have total := sum_le_sum (s:=range 3) (fun t _ => one t)
  simp_rw [count] at total
  rw [sum_comm] at total
  simp only [pairRow_card,sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at total
  have weight : (∑c∈C, (if c+3∈C then 3 else 4 : ℕ))+(pairs C 3).card=4*C.card := by
    have ind : (pairs C 3).card = ∑c∈C, if c+3∈C then 1 else 0 := by
      exact Finset.card_filter (s:=C) (fun c => c+3∈C)
    rw [ind,←sum_add_distrib]
    calc
      _ = ∑_c∈C, (4:ℕ) := sum_congr rfl (by intro c hc; split_ifs <;> decide)
      _ = _ := by simp [mul_comm]
  change 4*C.card≤3*b (N+2)+(pairs C 3).card
  omega

/-- Uniformly recover at least seven thirteenths of the unrestricted maximum,
with an extension by only two positions. -/
theorem seven_thirteenths (N : ℕ) : 7*r 3 N ≤ 13*b (N+2) := by
  obtain ⟨A,fit,free,size⟩ := r_spec (by decide : 0<3) N
  have cap := of_free free
  have first := first_gain cap fit
  have fill := pair_repacking cap fit
  have cap' : Cap (pairs A 1) := fun _ hx _ hy _ hz e => cap _ (mem_filter.mp hx).1
    _ (mem_filter.mp hy).1 _ (mem_filter.mp hz).1 e
  have hmatch := card_le_card (covered_sub (pairs A 1) 3)
  rw [covered_card cap' (by decide : 0<3)] at hmatch
  omega

private theorem boundary (N H : ℕ) : b (N+H)≤b N+H := by
  obtain ⟨A,sub,cap,gap,size⟩ := b_spec (N+H)
  let S := A∩range N
  have keep : S.card≤b N := le_b inter_subset_right
    (fun _ hx _ hy _ hz eq => cap _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1 _ (mem_inter.mp hz).1 eq)
    (fun x hx hy => gap x (mem_inter.mp hx).1 (mem_inter.mp hy).1)
  have incl : A\range N ⊆ Ico N (N+H) := by
    intro x hx
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
    exact mem_Ico.mpr ⟨by have := mt mem_range.mpr hn; omega,mem_range.mp (sub hs)⟩
  have trim : (A\range N).card≤H := by simpa using card_le_card incl
  have e := card_sdiff_add_card_inter A (range N)
  change _+S.card=A.card at e
  omega

private theorem phase_repacking {A : Finset ℕ} (cap : Cap A) {N H : ℕ}
    (fit : A⊆range N) (i : ℕ) (hi : i<H) :
    2*A.card ≤ 3*b (N+H)+(pairs A (i+1)).card := by
  classical
  let C := A\pairs A (i+1)
  let L (t : ℕ) := A.filter (fun x => x%3=t)
  let R (t : ℕ) := C.filter (fun x => (x+i+1)%3=t)
  let S (t : ℕ) := L t ∪ (R t).image (·+i)
  have info (t : ℕ) (x : ℕ) (h : x∈S t) :
      (x∈A ∧ x%3=t) ∨ ∃c∈C, x=c+i ∧ (x+1)%3=t := by
    rcases mem_union.mp h with h|h
    · exact Or.inl (mem_filter.mp h)
    · obtain ⟨c,hc,rfl⟩ := mem_image.mp h
      exact Or.inr ⟨c,(mem_filter.mp hc).1,rfl,(mem_filter.mp hc).2⟩
  have count (t : ℕ) : (S t).card=(L t).card+(R t).card := by
    have dis : Disjoint (L t) ((R t).image (·+i)) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
      have l : (c+i)%3=t := (mem_filter.mp hx).2
      have r : (c+i+1)%3=t := (mem_filter.mp hc).2
      omega
    dsimp only [S]
    rw [card_union_of_disjoint dis,card_image_of_injective _ (add_left_injective i)]
  have gain (t : ℕ) : (S t).card≤b (N+H) := by
    apply le_b
    · intro x hx
      rcases info t x hx with ⟨hx,_⟩|⟨c,hc,rfl,_⟩
      · exact range_mono (by omega) (fit hx)
      · exact mem_range.mpr (by have := mem_range.mp (fit (mem_sdiff.mp hc).1); omega)
    · intro x hx y hy z hz eq
      rcases info t x hx with ⟨ax,rx⟩|⟨a,ax,ex,rx⟩ <;>
        rcases info t y hy with ⟨by',ry⟩|⟨b',by',ey,ry⟩ <;>
        rcases info t z hz with ⟨cz,rz⟩|⟨c,cz,ez,rz⟩
      all_goals first | omega | exact cap _ ax _ by' _ cz eq |
        have := cap _ (mem_sdiff.mp ax).1 _ (mem_sdiff.mp by').1 _ (mem_sdiff.mp cz).1 (by omega); omega
    · intro x hx hy
      rcases info t x hx with ⟨hx,rx⟩|⟨a,ha,ea,ra⟩ <;>
        rcases info t (x+1) hy with ⟨hy,ry⟩|⟨c,hc,ec,rc⟩
      all_goals first | omega | exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,
        (show x+1=a+(i+1) by omega) ▸ hy⟩)
  have splitL : (∑t∈range 3,(L t).card)=A.card :=
    (card_eq_sum_card_fiberwise (fun (x : ℕ) (_ : x∈A) => mem_range.mpr
      (Nat.mod_lt x (by decide : 0<3)))).symm
  have splitR : (∑t∈range 3,(R t).card)=C.card :=
    (card_eq_sum_card_fiberwise (fun (x : ℕ) (_ : x∈C) => mem_range.mpr
      (Nat.mod_lt (x+i+1) (by decide : 0<3)))).symm
  have total := sum_le_sum (s:=range 3) (fun t _ => gain t)
  simp_rw [count] at total
  rw [sum_add_distrib,splitL,splitR] at total
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at total
  have incl : pairs A (i+1) ⊆ A := filter_subset ..
  have loss : C.card+(pairs A (i+1)).card=A.card := by
    dsimp only [C]
    rw [card_sdiff_of_subset incl]
    exact Nat.sub_add_cancel (card_le_card incl)
  omega

/-- A quantitative all-scale two-thirds lower bound for forbidding gap one. -/
theorem two_thirds_finite (N H : ℕ) (hH : 0<H) :
    2*H*r 3 N ≤ 3*H*(b N+H) + r 3 N*r 3 H := by
  obtain ⟨A,fit,free,size⟩ := r_spec (by decide : 0<3) N
  obtain ⟨i,hi,cheap⟩ := Erdos142FixedDifferences.choose_step (b:=1) hH {1} A
    (by intro f hf; rw [mem_singleton.mp hf]; decide) free
  simp only [mem_singleton,exists_eq_left,one_mul,card_singleton] at cheap
  rw [Nat.add_comm 1 i] at cheap
  change H*(pairs A (i+1)).card ≤ A.card*r 3 H at cheap
  have lim := phase_repacking (of_free free) fit i hi
  have mul := Nat.mul_le_mul_left H lim
  have small := Nat.mul_le_mul_left (3*H) (boundary N H)
  rw [←size]
  nlinarith

open Filter

/-- For all sufficiently large intervals, a gap-one-free progression-free subset
recovers the fraction two thirds minus any prescribed positive error. -/
theorem two_thirds {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∃ B⊆range N, APFree 3 B ∧ Erdos142FixedDifferences.Avoid {1} B ∧
      (2/3-ε)*(r 3 N:ℝ) ≤ B.card := by
  let H := ack (4*3+1) (3+⌈1/ε⌉₊)+1
  have hp : 0<H := Nat.succ_pos _
  have hH : 0<(H:ℝ) := by exact_mod_cast hp
  have den : (r 3 H:ℝ) < ε*H :=
    density_lt_of_ack (by decide : 3≤3) he (Nat.le_succ _)
  have grow : Tendsto (fun N => (r 3 N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (r_tendsto 3 (by decide))
  filter_upwards [grow.eventually_ge_atTop (3*H/ε)] with N hn
  obtain ⟨B,sub,cap,gap,size⟩ := b_spec N
  refine ⟨B,sub,free_of_cap cap,?_,?_⟩
  · intro x hx f hf hy
    rw [mem_singleton.mp hf] at hy
    exact gap x hx hy
  · have cheap := two_thirds_finite N H hp
    have bound : 2*(H:ℝ)*r 3 N ≤ 3*H*(b N+H)+(r 3 N:ℝ)*r 3 H := by exact_mod_cast cheap
    have room := (div_le_iff₀ he).mp hn
    change 3*(H:ℝ)≤(r 3 N:ℝ)*ε at room
    rw [size]
    by_contra! h
    have := mul_pos (sub_pos.mpr h) hH
    have := mul_le_mul_of_nonneg_left room hH.le
    have := mul_le_mul_of_nonneg_left den.le (Nat.cast_nonneg (r 3 N) : (0:ℝ)≤_)
    nlinarith

private theorem three_interleave {A : Finset ℕ} (cap : Cap A) {N H : ℕ}
    (fit : A⊆range N) (i : ℕ) (hi : i<H) :
    2*A.card ≤ b (3*N+3*H)+(pairs A (i+1)).card := by
  classical
  let C := A\pairs A (i+1)
  let S := (A.image (fun a => 3*a)) ∪ C.image (fun a => 3*(a+i)+2)
  have info {x : ℕ} (h : x∈S) : (∃a∈A,x=3*a) ∨ ∃a∈C,x=3*(a+i)+2 := by
    rcases mem_union.mp h with h|h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact Or.inl ⟨a,ha,rfl⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact Or.inr ⟨a,ha,rfl⟩
  have gs : S.card≤b (3*N+3*H) := by
    apply le_b
    · intro x hx
      obtain ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩ := info hx
      · exact mem_range.mpr (by have := mem_range.mp (fit ha); omega)
      · exact mem_range.mpr (by have := mem_range.mp (fit (mem_sdiff.mp ha).1); omega)
    · intro x hx y hy z hz eq
      rcases info hx with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩ <;>
        rcases info hy with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩ <;>
        rcases info hz with ⟨c,hc,rfl⟩|⟨c,hc,rfl⟩
      all_goals first | omega | have := cap _ ha _ hv _ hc (by omega); omega |
        have := cap _ (mem_sdiff.mp ha).1 _ (mem_sdiff.mp hv).1 _ (mem_sdiff.mp hc).1 (by omega); omega
    · intro x hx hy
      rcases info hx with ⟨a,ha,ea⟩|⟨a,ha,ea⟩ <;>
        rcases info hy with ⟨c,hc,ec⟩|⟨c,hc,ec⟩
      all_goals first | omega | exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, (show c=a+(i+1) by omega) ▸ hc⟩)
  have dis : Disjoint (A.image (fun a => 3*a)) (C.image (fun a => 3*(a+i)+2)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,e⟩ := mem_image.mp hx
    obtain ⟨c,hc,e'⟩ := mem_image.mp hy
    omega
  have sz : S.card=A.card+C.card := by
    dsimp only [S]
    rw [card_union_of_disjoint dis,card_image_of_injective _ (by intro x y h; dsimp at h; omega),
      card_image_of_injective _ (by intro x y h; dsimp at h; omega)]
  have incl : pairs A (i+1)⊆A := filter_subset ..
  have loss : C.card+(pairs A (i+1)).card=A.card := by
    dsimp only [C]
    rw [card_sdiff_of_subset incl]
    exact Nat.sub_add_cancel (card_le_card incl)
  omega

/-- Interleaving two whole copies on different residues gives a lower bound
relative to the unrestricted maximum at the preceding ternary scale. -/
theorem ternary_finite (N H : ℕ) (hH : 0<H) :
    2*H*r 3 N ≤ H*(b (3*N)+3*H) + r 3 N*r 3 H := by
  obtain ⟨A,fit,free,size⟩ := r_spec (by decide : 0<3) N
  obtain ⟨i,hi,cheap⟩ := Erdos142FixedDifferences.choose_step (b:=1) hH {1} A
    (by intro f hf; rw [mem_singleton.mp hf]; decide) free
  simp only [mem_singleton,exists_eq_left,one_mul,card_singleton] at cheap
  rw [Nat.add_comm 1 i] at cheap
  change H*(pairs A (i+1)).card ≤ A.card*r 3 H at cheap
  have lim := three_interleave (of_free free) fit i hi
  have mul := Nat.mul_le_mul_left H lim
  have small := Nat.mul_le_mul_left H (boundary (3*N) (3*H))
  rw [←size]
  nlinarith

/-- The restricted extremum on a tripled interval is at least twice the
unrestricted extremum on the original one, up to a vanishing relative loss. -/
theorem ternary {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, (2-ε)*(r 3 N:ℝ) ≤ b (3*N) := by
  let H := ack (4*3+1) (3+⌈1/(ε/2)⌉₊)+1
  have hp : 0<H := Nat.succ_pos _
  have hH : 0<(H:ℝ) := by exact_mod_cast hp
  have den : (r 3 H:ℝ) < (ε/2)*H :=
    density_lt_of_ack (by decide : 3≤3) (half_pos he) (Nat.le_succ _)
  have grow : Tendsto (fun N => (r 3 N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (r_tendsto 3 (by decide))
  filter_upwards [grow.eventually_ge_atTop (6*H/ε)] with N hn
  have cheap := ternary_finite N H hp
  have bound : 2*(H:ℝ)*r 3 N ≤ H*(b (3*N)+3*H)+(r 3 N:ℝ)*r 3 H := by exact_mod_cast cheap
  have room := (div_le_iff₀ he).mp hn
  change 6*(H:ℝ)≤(r 3 N:ℝ)*ε at room
  by_contra! bad
  have := mul_pos (sub_pos.mpr bad) hH
  have := mul_le_mul_of_nonneg_left room hH.le
  have := mul_le_mul_of_nonneg_left den.le (Nat.cast_nonneg (r 3 N) : (0:ℝ)≤_)
  nlinarith

end Erdos142UnitGap
