import Erdos142RunDecomposition

/-! Stability of four-progression run compatibility under imperfect overlaps. -/
noncomputable section
namespace Erdos142RunCompatibility
open Finset Erdos142BoxPacking Erdos142Sifting
open scoped Classical
variable {G : Type*} [AddCommGroup G]

def bad (q : ℕ) (A : Finset G) (d : G) : Finset G := A.filter (fun x => ¬ Covered q A d x)

private theorem all_in_start {q : ℕ} (pos : 0<q) {A : Finset G} {h x : G} (full : Full q A h x) :
    x∈starts q A h := mem_filter.mpr ⟨by simpa using full ⟨0,pos⟩,full⟩

/-- Vertices failing to lie on a complete run contribute exactly the
shortfall in the number of complete runs. -/
theorem bad_count {q : ℕ} (pos : 0<q) {A : Finset G} (free : Avoids q (A:Set G)) {h : G} (nh : h≠0) :
    A.card = q*(starts q A h).card+(bad q A h).card := by
  let C := A.filter (Covered q (A:Set G) h)
  have sub : C ⊆ A := filter_subset ..
  have cf : Avoids q (C:Set G) := fun x d hx => free x d (fun i hi => sub (hx i hi))
  have cov : Runs q (C:Set G) h := by
    intro x hx
    obtain ⟨_,s,hs⟩ := mem_filter.mp hx
    exact ⟨s,fun j => mem_filter.mpr ⟨hs j,j,fun i => by
      rw [add_assoc,←add_zsmul,show (j.val:ℤ)-s.val+((i.val:ℤ)-j.val)=i.val-s.val by omega]; exact hs i⟩⟩
  have bases : starts q C h = starts q A h := by
    ext x
    constructor
    · intro hx
      obtain ⟨_,full⟩ := mem_filter.mp hx
      exact all_in_start pos (fun j => sub (full j))
    · intro hx
      obtain ⟨_,full⟩ := mem_filter.mp hx
      apply all_in_start pos
      intro j
      exact mem_filter.mpr ⟨full j,j,fun i => by
        rw [add_assoc,←add_zsmul,show (j.val:ℤ)+((i.val:ℤ)-j.val)=i.val by omega]; exact full i⟩
  have sz := starts_card pos cf nh cov
  rw [bases] at sz
  rw [sz]
  exact (card_filter_add_card_filter_not (s:=A) (Covered q (A:Set G) h)).symm

/-- Local obstructions transport by translation from six horizontal and five
vertical contacts. The finite certificate therefore has a linear error bound. -/
theorem bad_lower_four {A : Finset G} (free : Avoids 3 (A:Set G)) {h g : G} (nh : h≠0)
    (ne : h≠g) (no : h≠-g) :
    (bad 3 (starts 3 A h) g).card ≤ 6*(bad 3 A h).card+5*(bad 3 A g).card := by
  classical
  let moved (C : Finset (ℤ×ℤ)) (E : Finset G) := C.biUnion (fun c => E.image (fun y => y-(c.1 • h+c.2 • g)))
  have size (C : Finset (ℤ×ℤ)) (E : Finset G) : (moved C E).card ≤ C.card*E.card := calc
    _ ≤ ∑c∈C,(E.image (fun y => y-(c.1 • h+c.2 • g))).card := card_biUnion_le
    _ ≤ ∑_∈C,E.card := sum_le_sum (fun _ _ => card_image_le)
    _ = _ := by simp
  have safe {x d : G} {C : Finset (ℤ×ℤ)} (no_bad : x∉moved C (bad 3 A d)) (i j : ℤ)
      (member : (i,j)∈C) (occupied : x+i • h+j • g∈A) : Covered 3 (A:Set G) d (x+i • h+j • g) := by
    by_contra hn
    apply no_bad (mem_biUnion.mpr ⟨(i,j),member,mem_image.mpr ⟨_,mem_filter.mpr ⟨occupied,hn⟩,?_⟩⟩)
    dsimp; abel
  have sub : bad 3 (starts 3 A h) g ⊆ moved horizontalContacts (bad 3 A h) ∪ moved verticalContacts (bad 3 A g) := by
    intro x hx
    obtain ⟨base,missing⟩ := mem_filter.mp hx
    by_contra barr
    obtain ⟨a,b⟩ := not_or.mp (by simpa only [mem_union] using barr)
    obtain ⟨s,hs⟩ := four_local free x h g nh ne no (safe a) (safe b) (mem_filter.mp base).2
    apply missing ⟨s,fun j => all_in_start (by decide : 0<3) (fun i => ?_)⟩
    rw [add_right_comm]; exact hs i j
  have bound := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (size ..) (size ..)))
  simpa only [show horizontalContacts.card=6 by decide,show verticalContacts.card=5 by decide] using bound

/-- A quantitative box survives the simultaneous restriction to the starts
of any set of near-maximal directions. -/
theorem robust_four_cube (A H : Finset G) (free : Avoids 3 (A:Set G))
    (nz : ∀g∈H,g≠0) (signs : ∀g∈H,-g∉H) (u : ℕ) (few : ∀g∈H,(bad 3 A g).card ≤ u) :
    ∃ B : Finset G, (∀b∈B,∀w : G→Fin 3,b+∑g∈H,(w g).val • g∈A) ∧
      A.card ≤ 3^H.card*B.card+(∑j∈range H.card,33^j)*u := by
  classical
  induction H using Finset.induction_on generalizing A u with
  | empty => exact ⟨A,fun b hb w => by simpa using hb,by simp⟩
  | @insert h H hh ih =>
    let C := starts 3 A h
    have hi := mem_insert_self h H
    have sub := fun g (hg : g∈H) => mem_insert_of_mem (b:=h) hg
    have cf : Avoids 3 (C:Set G) := fun x d hyp => free x d (fun i hi => (mem_filter.mp (hyp i hi)).1)
    have size := bad_count (by decide : 0<3) free (nz h hi)
    have hbad := few h hi
    obtain ⟨B,words,bs⟩ := ih C cf (fun g hg => nz g (sub g hg))
      (fun g hg hn => signs g (sub g hg) (sub _ hn)) (11*u) (by
        intro g hg
        have b := bad_lower_four free (nz h hi) (fun eq => hh (eq.symm ▸ hg))
          (fun eq => signs g (sub g hg) (eq ▸ hi))
        have := few g (sub g hg)
        change (bad 3 (starts 3 A h) g).card ≤ 11*u
        omega)
    refine ⟨B,?_,?_⟩
    · intro b hb w
      have box := (mem_filter.mp (words b hb w)).2 (w h)
      rw [sum_insert hh]
      simpa [add_comm,add_left_comm,add_assoc] using box
    · have geom (m : ℕ) : (∑j∈range (m+1),33^j)=33*(∑j∈range m,33^j)+1 := by
        rw [sum_range_succ',mul_sum]; simp [pow_succ,mul_comm]
      rw [card_insert_of_notMem hh,pow_succ,geom,Nat.mul_right_comm (3^H.card) 3 B.card,add_mul,one_mul]
      dsimp [C] at bs
      nlinarith only [size,hbad,bs]

private theorem covered_in_triple {A : Finset G} {x g : G} (a : x∈A) (b : x+g∈A) (c : x+g+g∈A)
    (s : Fin 3) : Covered 3 (A:Set G) g (x+(s.val:ℤ) • g) := by
  refine ⟨s,fun j => ?_⟩
  rw [add_assoc,←add_zsmul,show (s.val:ℤ)+((j.val:ℤ)-s.val)=j.val by omega]
  fin_cases j
  · simpa using a
  · simpa using b
  · simpa [two_zsmul,add_assoc] using c

/-- Relative to the largest possible edge count, at most twice the deficit
`2|A|−3 diffCount A g` can be outside complete three-site runs. -/
theorem bad_three_bound {A : Finset G} (free : Avoids 3 (A:Set G)) {g : G} (ng : g≠0) :
    (bad 3 A g).card+6*diffCount A g ≤ 4*A.card := by
  classical
  let E := A.filter (fun x=>x+g∉A)
  let E₁ := E.filter (fun x=>x-g∈A)
  let E₂ := E.filter (fun x=>x-g-g∈A)
  let D := E.filter (fun x=>x-g∉A ∨ x-g-g∉A)
  have stop {x : G} (hi : x∈A) (hj : x+g∈A) (hk : x+g+g∈A) : x+g+g+g∉A := by
    intro last
    apply ng (free x g ?_)
    intro j jl
    interval_cases j
    · simpa using hi
    · simpa using hj
    · simpa [two_zsmul,add_assoc] using hk
    · simpa [show (3:ℤ) • g=g+g+g by abel,add_assoc] using last
  have cover : A ⊆ E ∪ (E₁.image (·-g) ∪ E₂.image (fun e=>e-g-g)) := by
    intro x hx
    by_cases h1 : x+g∈A
    · by_cases h2 : x+g+g∈A
      · apply mem_union_right; apply mem_union_right
        exact mem_image.mpr ⟨x+g+g,mem_filter.mpr ⟨mem_filter.mpr ⟨h2,stop hx h1 h2⟩,by simpa using hx⟩,by simp⟩
      · apply mem_union_right; apply mem_union_left
        exact mem_image.mpr ⟨x+g,mem_filter.mpr ⟨mem_filter.mpr ⟨h1,h2⟩,by simpa using hx⟩,by simp⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h1⟩)
  have count : A.card ≤ E.card+(E₁.card+E₂.card) := (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)) _))
  have dsub : D ⊆ (E.filter (fun x=>x-g∉A)) ∪ E.filter (fun x=>x-g-g∉A) := by
    intro x hx
    obtain ⟨he,left|right⟩ := mem_filter.mp hx
    · exact mem_union_left _ (mem_filter.mpr ⟨he,left⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he,right⟩)
  have dc := (card_le_card dsub).trans (card_union_le ..)
  have c₁ : E₁.card+(E.filter (fun x=>x-g∉A)).card=E.card := card_filter_add_card_filter_not ..
  have c₂ : E₂.card+(E.filter (fun x=>x-g-g∉A)).card=E.card := card_filter_add_card_filter_not ..
  have bsub : bad 3 A g ⊆ D ∪ D.image (·-g) := by
    intro x hx
    obtain ⟨base,notfull⟩ := mem_filter.mp hx
    by_cases p : x+g∈A
    · have p2 : x+g+g∉A := fun hh => notfull (by simpa using covered_in_triple base p hh (0:Fin 3))
      have m : x-g∉A := by
        intro hh
        exact notfull (by simpa using covered_in_triple (g:=g) hh (by simpa using base) (by simpa using p) (1:Fin 3))
      exact mem_union_right _ (mem_image.mpr ⟨x+g,mem_filter.mpr ⟨mem_filter.mpr ⟨p,p2⟩,Or.inr (by simpa using m)⟩,by simp⟩)
    · apply mem_union_left
      apply mem_filter.mpr ⟨mem_filter.mpr ⟨base,p⟩,?_⟩
      by_contra! both
      exact notfull (by simpa [two_zsmul,←add_assoc] using
        covered_in_triple (g:=g) both.2 (by simpa using both.1) (by simpa using base) (2:Fin 3))
  have bc := (card_le_card bsub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  have edges : diffCount A g+E.card=A.card := card_filter_add_card_filter_not ..
  omega

/-- Near-maximal shifts on an arbitrary cap cost essentially `4/3` in
ambient density until the explicit geometric error exhausts the source. -/
theorem robust_four_packing [Fintype G] (A H : Finset G) (free : Avoids 3 (A:Set G))
    (nz : ∀g∈H,g≠0) (signs : ∀g∈H,-g∉H) (e : ℕ)
    (deficit : ∀g∈H,2*A.card ≤ 3*diffCount A g+e) :
    4^H.card*A.card ≤ 3^H.card*Fintype.card G+4^H.card*(∑j∈range H.card,33^j)*(2*e) := by
  have few (g : G) (hg : g∈H) : (bad 3 A g).card ≤ 2*e := by
    have := bad_three_bound free (nz g hg)
    have := deficit g hg
    omega
  obtain ⟨B,bw,sz⟩ := robust_four_cube A H free nz signs (2*e) few
  have pc := word_packing (by decide : 2≤3) A B H free nz bw
  have bound := Nat.mul_le_mul_left (4^H.card) sz
  have pack := Nat.mul_le_mul_left (3^H.card) pc
  change 3^H.card*(B.card*4^H.card) ≤ _ at pack
  nlinarith only [bound, pack]

private theorem extended_word (A H U : Finset G) (b h : G) (sub : U⊆H) (hh : h∈H) (hu : h∉U)
    (word : ∀w : G→Fin 3,b+∑g∈H,(w g).val • g∈A) (l : Fin 3) : b+(∑ g∈U,g)+l.val • h∈A := by
  classical
  let w (g : G) : Fin 3 := if g=h then l else if g∈U then 1 else 0
  have site (g : G) : (w g).val • g = (if g∈U then g else 0)+(if g=h then l.val • h else 0) := by
    by_cases eq : g=h
    · subst g; simp [w,hu]
    · by_cases gu : g∈U <;> simp [w,eq,gu]
  have sm : ∑g∈H,(w g).val • g = (∑g∈U,g)+l.val • h := by
    simp only [site,sum_add_distrib,sum_ite_eq',hh,ite_true,←sum_filter]
    rw [show H.filter (·∈U)=U by ext g; simp; exact fun gu => sub gu]
  rw [add_assoc,←sm]; exact word w

private theorem subset_sums_unique (A H : Finset G) (free : Avoids 3 (A:Set G))
    (nz : ∀g∈H,g≠0) (b : G) (word : ∀w : G→Fin 3,b+∑g∈H,(w g).val • g∈A)
    {S T : Finset G} (ss : S⊆H) (ts : T⊆H) (eq : ∑g∈S,g=∑g∈T,g) : S=T := by
  classical
  have contain (X Y : Finset G) (xs : X⊆H) (ys : Y⊆H) (same : ∑g∈X,g=∑g∈Y,g) : X⊆Y := by
    intro h xh
    by_contra yh
    let a := b+∑g∈X.erase h,g
    have next : a+h=b+∑g∈Y,g := by dsimp [a]; rw [add_assoc,sum_erase_add _ _ xh,same]
    have full (l : Fin 3) : (a+h)+l.val • h∈A := next ▸ extended_word A H Y b h ys (xs xh) yh word l
    have first : a∈A := by
      simpa [a] using (extended_word A H (X.erase h) b h ((erase_subset ..).trans xs)
        (xs xh) (by simp) word 0)
    apply nz h (xs xh) (free a h ?_)
    intro n hn
    interval_cases n
    · simpa using first
    · simpa using full 0
    · simpa [two_nsmul,two_zsmul,add_assoc] using full 1
    · simpa [show (3:ℤ) • h=h+h+h by abel,two_nsmul,add_assoc] using full 2
  exact Subset.antisymm (contain S T ss ts eq) (contain T S ts ss eq.symm)

/-- An all-scale bound for almost-maximal four-progression shifts. For any
fixed `m`, a vanishing relative deficit eventually forces all `m`-point
subset sums of the shift collection to be distinct. -/
theorem four_choose_bound [Fintype G] (A P : Finset G) (free : Avoids 3 (A:Set G))
    (nz : ∀g∈P,g≠0) (signs : ∀g∈P,-g∉P) (m e : ℕ)
    (deficit : ∀g∈P,2*A.card ≤ 3*diffCount A g+e)
    (safe : (∑j∈range (2*m),33^j)*(2*e)<A.card) : P.card.choose m ≤ Fintype.card G := by
  classical
  rw [←card_powersetCard,←card_univ]
  apply card_le_card_of_injOn (fun S : Finset G => ∑g∈S,g) (fun _ _ => mem_univ _)
  intro S s T t eq
  obtain ⟨ss,sc⟩ := mem_powersetCard.mp s
  obtain ⟨ts,tc⟩ := mem_powersetCard.mp t
  let H := S∪T
  have sub : H⊆P := union_subset ss ts
  have small : H.card ≤ 2*m := (card_union_le S T).trans (by omega)
  obtain ⟨B,words,bs⟩ := robust_four_cube A H free (fun g hg => nz g (sub hg))
    (fun g hg hn => signs g (sub hg) (sub hn)) (2*e) (by
      intro g hg
      have := deficit g (sub hg)
      have := bad_three_bound free (nz g (sub hg))
      omega)
  have budget := Nat.mul_le_mul_right (2*e) (sum_le_sum_of_subset_of_nonneg (f:=fun j=>33^j)
    (range_mono small) (fun _ _ _ => Nat.zero_le _))
  have bn : B.Nonempty := by
    by_contra! empty
    simp [empty] at bs
    omega
  obtain ⟨b,hb⟩ := bn
  exact subset_sums_unique A H free (fun g hg => nz g (sub hg)) b (words b hb) subset_union_left subset_union_right eq

end Erdos142RunCompatibility
