import Erdos142RunCompatibility
import Erdos142Sifting

/-! Decomposition into boxes from pairwise compatibility of perfect runs. -/
noncomputable section
namespace Erdos142RunCompatibility
open Finset Erdos142BoxPacking
open scoped Classical
variable {G : Type*} [AddCommGroup G]

def Full (q : ℕ) (A : Set G) (d x : G) : Prop := ∀ i : Fin q, x+(i.val:ℤ) • d∈A

def Aligns (q : ℕ) (A : Set G) (h g : G) : Prop := ∀ x, Full q A h x →
  ∃ s : Fin q, ∀ i j : Fin q, x+(i.val:ℤ) • h+((j.val:ℤ)-s.val) • g∈A

def starts (q : ℕ) (A : Finset G) (h : G) : Finset G := A.filter (Full q A h)

private theorem offset_unique {q : ℕ} {A : Set G} (free : Avoids q A) {d : G} (nd : d≠0)
    (x : G) (s t : Fin q) (hs : ∀ j : Fin q, x+((j.val:ℤ)-s.val) • d∈A)
    (ht : ∀ j : Fin q, x+((j.val:ℤ)-t.val) • d∈A) : s=t := by
  have ordered (u v : Fin q) (small : u.val<v.val)
      (hu : ∀ j : Fin q, x+((j.val:ℤ)-u.val) • d∈A) (hv : ∀ j : Fin q, x+((j.val:ℤ)-v.val) • d∈A) : False := by
    apply nd (free (x-(v.val:ℤ) • d) d ?_)
    intro j hj
    by_cases lt : j<q
    · have he : (x-(v.val:ℤ) • d)+(j:ℤ) • d = x+((j:ℤ)-v.val) • d := by rw [sub_zsmul]; abel
      rw [he]; exact hv ⟨j,lt⟩
    · have eq : j=q := by omega
      let i : Fin q := ⟨q-v.val+u.val,by omega⟩
      have num : (i.val:ℤ)-u.val = j-v.val := by dsimp [i]; omega
      have he : (x-(v.val:ℤ) • d)+(j:ℤ) • d = x+((j:ℤ)-v.val) • d := by rw [sub_zsmul]; abel
      rw [he,←num]; exact hu i
  by_contra ne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with l|r
  · exact ordered s t l hs ht
  · exact ordered t s r ht hs

private theorem start_sub (q : ℕ) (A : Finset G) (h : G) : starts q A h ⊆ A := filter_subset ..

private theorem start_iff {q : ℕ} (pos : 0<q) {A : Finset G} {h x : G} : x∈starts q A h ↔ Full q A h x := by
  refine ⟨fun hx => (mem_filter.mp hx).2, fun all => mem_filter.mpr ⟨?_,all⟩⟩
  simpa using all ⟨0,pos⟩

private theorem shifted (x d : G) (s j : ℤ) : (x-s • d)+j • d = x+(j-s) • d := by
  rw [sub_zsmul]; abel

/-- The bases of the `h`-runs occupy exactly a `1/q` fraction of the source. -/
theorem starts_card {q : ℕ} (pos : 0<q) {A : Finset G} (free : Avoids q (A:Set G))
    {h : G} (nh : h≠0) (run : Runs q (A:Set G) h) : q*(starts q A h).card = A.card := by
  classical
  let B := starts q A h
  let E := B ×ˢ (univ : Finset (Fin q))
  let f (p : G×Fin q) := p.1+(p.2.val:ℤ) • h
  have full (b : G) (hb : b∈B) : Full q (A:Set G) h b := (start_iff pos).mp hb
  have onto : E.image f = A := by
    ext x
    constructor
    · rintro hx
      obtain ⟨⟨b,i⟩,hi,rfl⟩ := mem_image.mp hx
      exact full _ (mem_product.mp hi).1 i
    · intro hx
      obtain ⟨s,hs⟩ := run x hx
      apply mem_image.mpr
      refine ⟨(x-(s.val:ℤ) • h,s),mem_product.mpr ⟨(start_iff pos).mpr (fun j => ?_),mem_univ _⟩,?_⟩
      · rw [shifted]; exact hs j
      · simp [f]
  have inj : Set.InjOn f (↑E) := by
    rintro ⟨b,i⟩ bi ⟨c,j⟩ cj eq
    change b+(i.val:ℤ) • h=c+(j.val:ℤ) • h at eq
    have make (a : G) (n : Fin q) (ha : a∈B) (m : Fin q) :
        (a+(n.val:ℤ) • h)+((m.val:ℤ)-n.val) • h∈A := by
      rw [sub_zsmul,show a+(n.val:ℤ) • h+((m.val:ℤ) • h+ -((n.val:ℤ) • h))=a+(m.val:ℤ) • h by abel]
      exact full a ha m
    have ij := offset_unique free nh _ i j (make b i (mem_product.mp bi).1)
      (fun m => eq ▸ make c j (mem_product.mp cj).1 m)
    subst j
    exact Prod.ext (add_right_cancel eq) rfl
  calc q*B.card = E.card := by simp [E,mul_comm]
       _ = (E.image f).card := (card_image_of_injOn inj).symm
       _ = A.card := congrArg card onto

private theorem close {q : ℕ} (pos : 0<q) {A : Finset G} (free : Avoids q (A:Set G)) {h d : G} (nd : d≠0)
    (align : Aligns q (A:Set G) h d) {x : G} (hx : x∈starts q A h) (s : Fin q)
    (inA : ∀ j : Fin q, x+((j.val:ℤ)-s.val) • d∈A) :
    ∀ j : Fin q, x+((j.val:ℤ)-s.val) • d∈starts q A h := by
  obtain ⟨t,grid⟩ := align x ((start_iff pos).mp hx)
  have xt (j : Fin q) : x+((j.val:ℤ)-t.val) • d∈A := by simpa using grid ⟨0,pos⟩ j
  have eq := offset_unique free nd x s t inA xt
  subst t
  intro j
  apply (start_iff pos).mpr
  intro i
  simpa only [add_right_comm x] using grid i j

/-- A pairwise compatible family restricts to the bases of one direction. -/
theorem restrict_runs {q : ℕ} (pos : 0<q) {A : Finset G} (free : Avoids q (A:Set G)) {h d : G} (nd : d≠0)
    (align : Aligns q (A:Set G) h d) (run : Runs q (A:Set G) d) : Runs q (starts q A h : Set G) d := by
  intro x hx
  obtain ⟨s,hs⟩ := run x (start_sub q A h hx)
  exact ⟨s,close pos free nd align hx s hs⟩

theorem restrict_aligns {q : ℕ} (pos : 0<q) {A : Finset G} (free : Avoids q (A:Set G)) {h g d : G} (nd : d≠0)
    (hd : Aligns q (A:Set G) h d) (gd : Aligns q (A:Set G) g d) : Aligns q (starts q A h : Set G) g d := by
  intro x horizontal
  obtain ⟨s,grid⟩ := gd x (fun i => start_sub q A h (horizontal i))
  exact ⟨s,fun i => close pos free nd hd (horizontal i) s (grid i)⟩

/-- Exact finite decomposition into disjoint `q`-site boxes. -/
theorem decompose {q : ℕ} (pos : 0<q) (A H : Finset G) (an : A.Nonempty) (free : Avoids q (A:Set G))
    (nz : ∀ g∈H,g≠0) (runs : ∀ g∈H,Runs q (A:Set G) g)
    (align : ∀ h∈H,∀ g∈H,h≠g → Aligns q (A:Set G) h g) :
    ∃ B : Finset G, B.Nonempty ∧ q^H.card * B.card=A.card ∧
      ∀ b∈B,∀ w : G → Fin q, b+∑g∈H,(w g).val • g∈A := by
  classical
  induction H using Finset.induction_on generalizing A with
  | empty => exact ⟨A,an,by simp,fun b hb w => by simpa using hb⟩
  | @insert h H hh ih =>
    let C := starts q A h
    have hin := mem_insert_self h H
    have sub := fun g (hg : g∈H) => mem_insert_of_mem (b:=h) hg
    have cs : q*C.card=A.card := starts_card pos free (nz h hin) (runs h hin)
    have cn : C.Nonempty := by
      by_contra! ce
      simp [ce] at cs
      have := an.card_pos
      omega
    have cf : Avoids q (C:Set G) := fun x d hd => free x d (fun i hi => start_sub q A h (hd i hi))
    have ha (g : G) (hg : g∈H) := align h hin g (sub g hg) (fun eq => hh (eq.symm ▸ hg))
    obtain ⟨B,bn,sz,words⟩ := ih C cn cf (fun g hg => nz g (sub g hg))
      (fun g hg => restrict_runs pos free (nz g (sub g hg)) (ha g hg) (runs g (sub g hg)))
      (fun g hg d hd ne => restrict_aligns pos free (nz d (sub d hd)) (ha d hd)
        (align g (sub g hg) d (sub d hd) ne))
    refine ⟨B,bn,?_,?_⟩
    · rw [card_insert_of_notMem hh,pow_succ,mul_right_comm,sz,Nat.mul_comm,cs]
    · intro b hb w
      have box := (start_iff pos).mp (words b hb w) (w h)
      rw [sum_insert hh]
      simpa [add_comm,add_left_comm,add_assoc] using box

/-- Equality in the overlap bound forces every directional run to have `q`
sites. Count each site by its first forward endpoint and its distance from it. -/
theorem runs_of_maximum {q : ℕ} (pos : 0<q) {A : Finset G} (free : Avoids q (A:Set G))
    {g : G} (ng : g≠0) (maximal : q * Erdos142Sifting.diffCount A g = (q-1)*A.card) :
    Runs q (A:Set G) g := by
  classical
  let E := A.filter (fun x => x+g∉A)
  let T := E ×ˢ (univ : Finset (Fin q))
  let f (w : G×Fin q) := w.1-(w.2.val:ℤ) • g
  have sub : A ⊆ T.image f := by
    intro x hx
    have exists_miss : ∃ i : ℕ, i≤q ∧ x+(i:ℤ) • g∉A := by
      by_contra! all
      exact ng (free x g all)
    let t := Nat.find exists_miss
    obtain ⟨tq,tm⟩ : t≤q ∧ x+(t:ℤ) • g∉A := Nat.find_spec exists_miss
    have tp : 0<t := by
      by_contra! no
      have tt : t=0 := by omega
      simp [tt,hx] at tm
    let j : Fin q := ⟨t-1,by omega⟩
    have prev : x+(j.val:ℤ) • g∈A := by
      by_contra miss
      exact (Nat.find_min exists_miss (show j.val<t by dsimp [j]; omega)) ⟨by omega,miss⟩
    have next : x+(j.val:ℤ) • g+g=x+(t:ℤ) • g := by
      rw [show (t:ℤ)=(j.val:ℤ)+1 by dsimp [j];omega,add_zsmul,one_zsmul,add_assoc]
    exact mem_image.mpr ⟨(x+(j.val:ℤ) • g,j),mem_product.mpr
      ⟨mem_filter.mpr ⟨prev,fun yes => tm (next ▸ yes)⟩,mem_univ _⟩,by simp [f]⟩
  have ew : E.card+Erdos142Sifting.diffCount A g = A.card := by
    simpa [E,Erdos142Sifting.diffCount,Nat.add_comm] using card_filter_add_card_filter_not (s:=A) (fun x=>x+g∈A)
  have eq : q*E.card=A.card := by
    have ca := congrArg (q*·) ew
    rw [Nat.mul_add,maximal] at ca
    have qm : q=(q-1)+1 := by omega
    conv_rhs at ca => rw [qm,Nat.add_mul,one_mul]
    omega
  have tc : (T.image f).card ≤ A.card := card_image_le.trans (by simpa [T,Nat.mul_comm] using eq.le)
  have same := eq_of_subset_of_card_le sub tc
  intro x hx
  obtain ⟨⟨e,j⟩,he,rfl⟩ := mem_image.mp (sub hx)
  let s : Fin q := ⟨q-1-j.val,by omega⟩
  refine ⟨s,fun i => ?_⟩
  let n : Fin q := ⟨q-1-i.val,by omega⟩
  have key : f (e,j)+((i.val:ℤ)-s.val) • g = f (e,n) := by
    have z : (i.val:ℤ)-s.val=j.val-(n.val:ℤ) := by dsimp [s,n]; omega
    rw [z]; dsimp [f]; rw [sub_zsmul]; abel
  rw [key]
  change f (e,n)∈A
  rw [same]
  exact mem_image.mpr ⟨(e,n),mem_product.mpr ⟨(mem_product.mp he).1,mem_univ _⟩,rfl⟩

/-- Nonlacunary decomposition for every set of maximal four-progression
shifts, with one representative of each unsigned step. -/
theorem four_decompose (A H : Finset G) (an : A.Nonempty) (free : Avoids 3 (A:Set G))
    (nz : ∀ g∈H,g≠0) (signs : ∀ g∈H,-g∉H)
    (maximal : ∀ g∈H,3*Erdos142Sifting.diffCount A g=2*A.card) :
    ∃ B : Finset G, B.Nonempty ∧ 3^H.card * B.card=A.card ∧
      ∀ b∈B,∀w : G→Fin 3,b+∑g∈H,(w g).val • g∈A := by
  have run (g : G) (hg : g∈H) := runs_of_maximum (q:=3) (by decide) free (nz g hg) (maximal g hg)
  exact decompose (by decide : 0<3) A H an free nz run (fun h hh g hg ne x hor =>
    four free x h g (nz h hh) ne (fun eq => signs g hg (eq ▸ hh)) (run h hh) (run g hg) hor)

/-- Enlarge a full box by one symbol per direction using progression avoidance. -/
theorem word_packing [Fintype G] {q : ℕ} (hq : 2≤q) (A B H : Finset G) (free : Avoids q (A:Set G))
    (nz : ∀g∈H,g≠0) (words : ∀b∈B,∀w : G→Fin q,b+∑g∈H,(w g).val • g∈A) :
    B.card*(q+1)^H.card ≤ Fintype.card G := by
  classical
  let π : (H→ℤ) →+ G := {
    toFun := fun z => ∑ i : H, z i • (i:G)
    map_zero' := by simp
    map_add' := by intro x y; simp [add_zsmul,sum_add_distrib] }
  have axes (i : H) : π (Pi.single i 1)≠0 := by
    change (∑ j : H, (Pi.single i (1:ℤ) : H→ℤ) j • (j:G))≠0
    simpa [Pi.single_apply,ite_smul] using nz i i.property
  have result := packing hq π axes (A:Set G) B free (by
    intro b hb z hz
    let w (a : G) : Fin q := if ha : a∈H then ⟨(z ⟨a,ha⟩).toNat,by
      have h := hz ⟨a,ha⟩; omega⟩ else ⟨0,by omega⟩
    have readout : ∑g∈H,(w g).val • g = π z := by
      rw [←sum_coe_sort]; apply sum_congr rfl
      intro i _
      have val : ((w i).val:ℤ)=z i := by simpa [w,i.property] using Int.toNat_of_nonneg (hz i).1
      rw [←val]; simp
    change b+π z∈A
    rw [←readout]; exact words b hb w)
  simpa using result

/-- In a four-progression-free source, each unsigned maximal shift costs a
factor of `4/3` in density. -/
theorem four_packing [Fintype G] (A H : Finset G) (an : A.Nonempty) (free : Avoids 3 (A:Set G))
    (nz : ∀ g∈H,g≠0) (signs : ∀ g∈H,-g∉H)
    (maximal : ∀ g∈H,3*Erdos142Sifting.diffCount A g=2*A.card) :
    4^H.card*A.card ≤ 3^H.card*Fintype.card G := by
  obtain ⟨B,_,size,words⟩ := four_decompose A H an free nz signs maximal
  have bound := word_packing (by decide : 2≤3) A B H free nz words
  rw [←size]
  calc _ = 3^H.card*(B.card*(3+1)^H.card) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ bound

end Erdos142RunCompatibility
