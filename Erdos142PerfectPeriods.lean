import Erdos142Sifting

/-! Pairings by distinct shifts in a three-term progression-free set. -/
noncomputable section
namespace Erdos142PerfectPeriods
open Finset Erdos142Sifting
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def Free (A : Finset G) : Prop :=
  ∀ x d, x ∈ A → x+d ∈ A → x+d+d ∈ A → d=0

def Covers (A : Finset G) (h : G) : Prop :=
  ∀ x ∈ A, x+h ∈ A ∨ x-h ∈ A

def lower (A : Finset G) (h : G) : Finset G :=
  A.filter (fun x => x+h ∈ A)

omit [DecidableEq G] in
private theorem covers_neg {A : Finset G} {h : G} (cov : Covers A h) : Covers A (-h) := by
  intro x hx
  simpa [sub_eq_add_neg,or_comm] using cov x hx

omit [DecidableEq G] in
/-- At an occupied corner, coverage at the two next vertices forces the
fourth corner. Choosing the other sign would make a nontrivial progression. -/
theorem corner {A : Finset G} (free : Free A) {x h b : G} (nh : h ≠ 0) (ne : b ≠ h)
    (x0 : x∈A) (xh : x+h∈A) (xb : x+b∈A)
    (ch : x+b+h∈A ∨ x+b-h∈A)
    (cb : x+b-h∈A → (x+b-h+b∈A ∨ x+b-h-b∈A)) : x+b+h∈A := by
  obtain hh | hh := ch
  · exact hh
  · obtain pos | neg := cb hh
    · have z := free (x+h) (b-h) xh (by simpa only [show x+h+(b-h)=x+b by abel] using xb)
        (by simpa only [show x+h+(b-h)+(b-h)=x+b-h+b by abel] using pos)
      exact (ne (sub_eq_zero.mp z)).elim
    · have z := free (x-h) h (by simpa only [show x+b-h-b=x-h by abel] using neg)
        (by simpa using x0) (by simpa using xh)
      exact (nh z).elim

/-- Restrict to the lower endpoints of `h`-edges. Every other perfect
pairing still covers this half of the original set. -/
theorem covers_lower {A : Finset G} (free : Free A) {h g : G} (nh : h ≠ 0)
    (ne : g ≠ h) (no : g ≠ -h) (ch : Covers A h) (cg : Covers A g) : Covers (lower A h) g := by
  intro x hx
  obtain ⟨x0,xh⟩ := mem_filter.mp hx
  have complete (b : G) (bb : b ≠ h) (cb : Covers A b) (xb : x+b∈A) : x+b∈lower A h :=
    mem_filter.mpr ⟨xb,corner free nh bb x0 xh xb (ch _ xb) (cb _)⟩
  obtain plus | minus := cg x x0
  · exact Or.inl (complete g ne cg plus)
  · right
    rw [sub_eq_add_neg] at minus ⊢
    exact complete (-g) (by intro eq; exact no (by simpa using congrArg Neg.neg eq)) (covers_neg cg) minus

private theorem lower_split {A : Finset G} (free : Free A) {h : G} (nh : h ≠ 0) :
    Disjoint (lower A h) ((lower A h).image (·+h)) := by
  apply disjoint_left.mpr
  intro x hx hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  obtain ⟨y0,yh⟩ := mem_filter.mp hy
  exact nh (free _ _ y0 yh (mem_filter.mp hx).2)

private theorem partition {A : Finset G} {h : G} (ch : Covers A h) :
    lower A h ∪ (lower A h).image (·+h) = A := by
  ext x
  constructor
  · intro hx
    obtain he | he := mem_union.mp hx
    · exact (mem_filter.mp he).1
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hy).2
  · intro hx
    obtain p | m := ch x hx
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,p⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨x-h,mem_filter.mpr ⟨m,by simpa using hx⟩,by simp⟩)

theorem lower_card {A : Finset G} (free : Free A) {h : G} (nh : h ≠ 0) (ch : Covers A h) :
    2*(lower A h).card = A.card := by
  calc _ = (lower A h ∪ (lower A h).image (·+h)).card := by
         rw [card_union_of_disjoint (lower_split free nh),card_image_of_injective _ (add_left_injective _)]
         omega
       _ = _ := congrArg card (partition ch)

/-- The source is a disjoint family of translates of one Boolean cube. The
base set consists of simultaneous lower endpoints of the prescribed shifts. -/
theorem decompose (A H : Finset G) (an : A.Nonempty) (free : Free A)
    (nz : ∀ g∈H, g ≠ 0) (signs : ∀ g∈H, -g ∉ H) (cov : ∀ g∈H, Covers A g) :
    ∃ B : Finset G, B.Nonempty ∧ 2^H.card * B.card = A.card ∧
      ∀ x, x∈A ↔ ∃ b∈B, ∃ S : Finset G, S⊆H ∧ x=b+∑g∈S,g := by
  induction H using Finset.induction_on generalizing A with
  | empty =>
    refine ⟨A,an,by simp,?_⟩
    intro x
    simp
  | @insert h H hh ih =>
    have hin := mem_insert_self h H
    have nh := nz h hin
    have size := lower_card free nh (cov h hin)
    have pos : (lower A h).Nonempty := card_pos.mp (by have := an.card_pos; omega)
    have sub := fun g (hg : g∈H) => mem_insert_of_mem (b := h) hg
    have nfree : Free (lower A h) := fun x d a b c =>
      free x d (mem_filter.mp a).1 (mem_filter.mp b).1 (mem_filter.mp c).1
    obtain ⟨B,bn,sz,repr⟩ := ih (lower A h) pos nfree (fun g hg => nz g (sub g hg))
      (fun g hg neg => signs g (sub g hg) (sub _ neg)) (fun g hg =>
        covers_lower free nh (fun eq => hh (eq ▸ hg))
          (fun eq => signs h hin (eq ▸ sub g hg)) (cov h hin) (cov g (sub g hg)))
    refine ⟨B,bn,?_,?_⟩
    · rw [card_insert_of_notMem hh,pow_succ,mul_right_comm,sz,Nat.mul_comm,size]
    · intro x
      rw [←partition (cov h hin),mem_union]
      constructor
      · rintro (lo|hi)
        · obtain ⟨b,hb,S,hs,eq⟩ := (repr _).mp lo
          exact ⟨b,hb,S,hs.trans (subset_insert ..),eq⟩
        · obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
          obtain ⟨b,hb,S,hs,rfl⟩ := (repr _).mp hy
          refine ⟨b,hb,insert h S,insert_subset_insert _ hs,?_⟩
          rw [sum_insert (fun hmem => hh (hs hmem))]; abel
      · rintro ⟨b,hb,S,hs,rfl⟩
        by_cases hinS : h ∈ S
        · right
          have rest : S.erase h ⊆ H := fun g hg =>
            (mem_insert.mp (hs (mem_of_mem_erase hg))).resolve_left (ne_of_mem_erase hg)
          exact mem_image.mpr ⟨b+∑g∈S.erase h,g,(repr _).mpr ⟨b,hb,_,rest,rfl⟩,by
            rw [add_assoc,sum_erase_add _ _ hinS]⟩
        · left
          exact (repr _).mpr ⟨b,hb,S,fun g hg => (mem_insert.mp (hs hg)).resolve_left
            (fun eq => hinS (eq ▸ hg)),rfl⟩

/-- Distinct perfect unsigned shifts consume independent binary choices. -/
theorem power_bound (A H : Finset G) (an : A.Nonempty) (free : Free A)
    (nz : ∀ g∈H, g ≠ 0) (signs : ∀ g∈H, -g ∉ H) (cov : ∀ g∈H, Covers A g) :
    2^H.card ≤ A.card := by
  obtain ⟨B,bn,sz,_⟩ := decompose A H an free nz signs cov
  rw [←sz]
  exact Nat.le_mul_of_pos_right _ bn.card_pos

/-- Maximum possible overlap is attained exactly when the shift's edges
cover the entire source. -/
theorem covers_of_equality {A : Finset G} (free : Free A) {h : G} (nh : h ≠ 0)
    (eq : 2 * diffCount A h = A.card) : Covers A h := by
  let B := lower A h
  have hsub : B ∪ B.image (·+h) ⊆ A := by
    intro x hx
    obtain a | a := mem_union.mp hx
    · exact (mem_filter.mp a).1
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp a
      exact (mem_filter.mp hy).2
  have size : (B ∪ B.image (·+h)).card = A.card := by
    rw [card_union_of_disjoint (lower_split free nh),card_image_of_injective _ (add_left_injective _)]
    simpa only [two_mul,lower,diffCount] using eq
  have same := eq_of_subset_of_card_le hsub size.ge
  intro x hx
  rw [←same] at hx
  obtain c | c := mem_union.mp hx
  · exact Or.inl (mem_filter.mp c).2
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp c
    exact Or.inr (by simpa using (mem_filter.mp hy).1)

/-- Vertices incident to no edge of unsigned difference `h`. -/
def missed (A : Finset G) (h : G) : Finset G :=
  A.filter (fun x => x+h∉A ∧ x-h∉A)

private def partner (A : Finset G) (g x : G) : G :=
  if x ∉ A then x else if x+g∈A then x+g else if x-g∈A then x-g else x

private theorem partner_involutive {A : Finset G} (free : Free A) {g : G} (ng : g ≠ 0) :
    Function.Involutive (partner A g) := by
  intro x
  by_cases hx : x∈A
  · by_cases hp : x+g∈A
    · have nottwo : x+g+g∉A := fun two => ng (free _ _ hx hp two)
      simp [partner,hx,hp,nottwo]
    · by_cases hm : x-g∈A
      · simp [partner,hx,hp,hm]
      · simp [partner,hx,hp,hm]
  · simp [partner,hx]

/-- Quantitative corner propagation. Missing vertices after restricting to
one edge fiber are charged to three missing-vertex sets in the original cap. -/
theorem missed_lower {A : Finset G} (free : Free A) {h g : G} (nh : h ≠ 0) (ng : g ≠ 0)
    (ne : g ≠ h) (no : g ≠ -h) :
    (missed (lower A h) g).card ≤ 2*(missed A g).card + (missed A h).card := by
  classical
  let M := missed (lower A h) g
  let J := M.filter (fun x => x∉missed A g)
  let K := J.filter (fun x => partner A g x ∉ missed A h)
  have first : M ⊆ J ∪ missed A g := by
    intro x hx
    by_cases m : x∈missed A g
    · exact mem_union_right _ m
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,m⟩)
  have pinj := (partner_involutive free ng).injective
  have second : (J \ K).card ≤ (missed A h).card := by
    apply card_le_card_of_injOn _ _ pinj.injOn
    intro x hx
    exact Classical.byContradiction (fun hn => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hn⟩))
  have third : K.card ≤ (missed A g).card := by
    apply card_le_card_of_injOn (fun x => partner A g x - h) _ ((sub_left_injective.comp pinj).injOn)
    intro x hx
    obtain ⟨xj,notm⟩ := mem_filter.mp hx
    obtain ⟨xm,notg⟩ := mem_filter.mp xj
    obtain ⟨xl,notplus,notminus⟩ := mem_filter.mp xm
    obtain ⟨x0,xh⟩ := mem_filter.mp xl
    have choose (b : G) (bb : b≠h) (xb : x+b∈A) (pe : partner A g x=x+b)
        (nxl : x+b∉lower A h) (equiv : ∀ y, y+b∈A ∨ y-b∈A ↔ y+g∈A ∨ y-g∈A) : partner A g x-h∈missed A g := by
      rw [pe] at notm ⊢
      have off : x+b+h∉A := fun hh => nxl (mem_filter.mpr ⟨xb,hh⟩)
      have back : x+b-h∈A := Classical.byContradiction (fun hn => notm (mem_filter.mpr ⟨xb,off,hn⟩))
      have stop : ¬(x+b-h+g∈A ∨ x+b-h-g∈A) := fun step =>
        off (corner free nh bb x0 xh xb (Or.inr back) (fun _ => (equiv _).mpr step))
      exact mem_filter.mpr ⟨back,not_or.mp stop⟩
    by_cases xp : x+g∈A
    · exact choose g ne xp (by simp [partner,x0,xp]) notplus (fun _ => Iff.rfl)
    · have xm : x-g∈A := Classical.byContradiction (fun hn => notg (mem_filter.mpr ⟨x0,xp,hn⟩))
      exact choose (-g) (fun z => no (by simpa using congrArg Neg.neg z)) (by simpa [sub_eq_add_neg] using xm)
        (by rw [partner,ite_eq_right (not_not.mpr x0),ite_eq_right xp,ite_eq_left xm,sub_eq_add_neg]) (by simpa [sub_eq_add_neg] using notminus)
        (fun _ => by simp [sub_eq_add_neg,or_comm])
  have c1 := (card_le_card first).trans (card_union_le ..)
  have c2 : J.card ≤ (J \ K).card + K.card := card_le_card_sdiff_add_card
  change M.card ≤ _
  omega

/-- Partition the source into the two endpoints of each edge and the
vertices that are missed by that direction. -/
theorem count_missed {A : Finset G} (free : Free A) {h : G} (nh : h ≠ 0) :
    A.card = 2*(lower A h).card + (missed A h).card := by
  let U := lower A h ∪ (lower A h).image (·+h)
  have memU (x : G) : x ∈ U ↔ x∈A ∧ (x+h∈A ∨ x-h∈A) := by
    constructor
    · intro hx
      obtain a|b := mem_union.mp hx
      · exact ⟨(mem_filter.mp a).1,Or.inl (mem_filter.mp a).2⟩
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp b
        exact ⟨(mem_filter.mp hy).2,Or.inr (by simpa using (mem_filter.mp hy).1)⟩
    · rintro ⟨a,b|c⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨a,b⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨x-h,mem_filter.mpr ⟨c,by simpa using a⟩,by simp⟩)
  have total : U ∪ missed A h = A := by
    ext x; rw [mem_union,memU,missed,mem_filter]; tauto
  have dis : Disjoint U (missed A h) := by
    apply disjoint_left.mpr
    intro x ux mx
    have := (mem_filter.mp mx).2
    have := (memU x).mp ux
    tauto
  have ceq := congrArg card total
  rw [card_union_of_disjoint dis,show U.card = 2*(lower A h).card by
    dsimp [U]; rw [card_union_of_disjoint (lower_split free nh),card_image_of_injective _ (add_left_injective _)]; omega] at ceq
  exact ceq.symm

/-- Restricting successively to the lower endpoints of all directions leaves
many translates of their full Boolean cube, with an explicit stability loss. -/
theorem robust_cube (A H : Finset G) (free : Free A)
    (nz : ∀ g∈H, g ≠ 0) (signs : ∀ g∈H, -g ∉ H) (u : ℕ)
    (few : ∀ g∈H, (missed A g).card ≤ u) :
    ∃ B : Finset G, (∀ b∈B, ∀ S : Finset G, S⊆H → b+∑g∈S,g ∈ A) ∧
      A.card ≤ 2^H.card * B.card + (∑j∈range H.card,6^j) * u := by
  induction H using Finset.induction_on generalizing A u with
  | empty => exact ⟨A,by simp,by simp⟩
  | @insert h H hh ih =>
    have hin := mem_insert_self h H
    have nh := nz h hin
    have sub := fun g (hg : g∈H) => mem_insert_of_mem (b:=h) hg
    have nfree : Free (lower A h) := fun x d a b c =>
      free x d (mem_filter.mp a).1 (mem_filter.mp b).1 (mem_filter.mp c).1
    have cost := count_missed free nh
    have hmiss := few h hin
    obtain ⟨B,bo,bs⟩ := ih (lower A h) nfree (fun g hg => nz g (sub g hg))
      (fun g hg neg => signs g (sub g hg) (sub _ neg)) (3*u) (by
        intro g hg
        have z := missed_lower free nh (nz g (sub g hg)) (fun eq => hh (eq ▸ hg))
          (fun eq => signs h hin (eq ▸ sub g hg))
        have := few g (sub g hg)
        omega)
    refine ⟨B,?_,?_⟩
    · intro b hb S hs
      by_cases hinS : h∈S
      · have rest : S.erase h ⊆ H := fun g hg =>
          (mem_insert.mp (hs (mem_of_mem_erase hg))).resolve_left (ne_of_mem_erase hg)
        have mx := (mem_filter.mp (bo b hb _ rest)).2
        rwa [add_assoc,sum_erase_add _ _ hinS] at mx
      · exact (mem_filter.mp (bo b hb S (fun g hg => (mem_insert.mp (hs hg)).resolve_left
            (fun eq => hinS (eq ▸ hg))))).1
    · have geom (m : ℕ) : (∑j∈range (m+1),6^j) = 6*(∑j∈range m,6^j)+1 := by
        rw [sum_range_succ',mul_sum]; simp [pow_succ,mul_comm]
      rw [card_insert_of_notMem hh,pow_succ,geom,Nat.mul_right_comm (2^H.card) 2 B.card,add_mul,one_mul]
      nlinarith only [cost,hmiss,bs]

private theorem partner_dir {A : Finset G} {x g : G} (hx : x∈A) (hit : x∉missed A g) :
    (partner A g x=x+g ∧ x+g∈A) ∨ (partner A g x=x-g ∧ x-g∈A) := by
  by_cases hp : x+g∈A
  · exact Or.inl ⟨by simp [partner,hx,hp],hp⟩
  · have hm : x-g∈A := Classical.byContradiction (fun hn => hit (mem_filter.mpr ⟨hx,hp,hn⟩))
    exact Or.inr ⟨by simp [partner,hx,hp,hm],hm⟩

private theorem signed_corner {A : Finset G} (free : Free A) {x a b : G} (ne : a≠b)
    (x0 : x∈A) (xa : x+a∈A) (xb : x+b∈A) (right : x+a∉missed A b) (left : x+b∉missed A a) :
    x+a+b∈A := by
  by_contra fail
  have f2 : x+b+a∉A := by simpa only [add_right_comm x b a] using fail
  have r : x+a-b∈A := Classical.byContradiction (fun hn => right (mem_filter.mpr ⟨xa,fail,hn⟩))
  have l : x+b-a∈A := Classical.byContradiction (fun hn => left (mem_filter.mpr ⟨xb,f2,hn⟩))
  have z := free (x+b-a) (a-b) l (by simpa only [show x+b-a+(a-b)=x by abel] using x0)
    (by simpa only [show x+b-a+(a-b)+(a-b)=x+a-b by abel] using r)
  exact ne (sub_eq_zero.mp z)

private theorem missed_neg (A : Finset G) (g : G) : missed A (-g)=missed A g := by
  ext x; simp [missed,sub_eq_add_neg,and_comm]

/-- Distinct directions with an aggregate edge count above three quarters
of the source force a quantitative number of complete parallelograms. -/
theorem squares_lower {A : Finset G} (free : Free A) {h g : G} (nh : h≠0) (ng : g≠0)
    (ne : g≠h) (no : g≠-h) :
    4*((lower A h).card+(lower A g).card) ≤ 3*A.card+4*(lower (lower A h) g).card := by
  let K := lower (lower A h) g
  let Q := (K ∪ K.image (·+h)) ∪ (K.image (·+g) ∪ K.image (fun z=>z+h+g))
  let E := (missed A h ∪ missed A g) ∪
    ((missed A g).image (partner A h) ∪ (missed A h).image (partner A g))
  have hrev := partner_involutive free nh
  have grev := partner_involutive free ng
  have cover : A ⊆ Q∪E := by
    intro x x0
    by_cases ex : x∈E
    · exact mem_union_right _ ex
    apply mem_union_left
    have goodh : x∉missed A h := fun bad => ex (mem_union_left _ (mem_union_left _ bad))
    have goodg : x∉missed A g := fun bad => ex (mem_union_left _ (mem_union_right _ bad))
    have crossh : partner A h x ∉ missed A g := fun bad => ex (mem_union_right _
      (mem_union_left _ (mem_image.mpr ⟨_,bad,hrev x⟩)))
    have crossg : partner A g x ∉ missed A h := fun bad => ex (mem_union_right _
      (mem_union_right _ (mem_image.mpr ⟨_,bad,grev x⟩)))
    have root (y : G) (a : y∈A) (b : y+h∈A) (c : y+g∈A) (d : y+h+g∈A) : y∈K :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨a,b⟩,mem_filter.mpr ⟨c,by rwa [add_right_comm]⟩⟩
    obtain ⟨p,ph⟩|⟨p,ph⟩ := partner_dir x0 goodh <;> rw [p] at crossh
    all_goals obtain ⟨s,sg⟩|⟨s,sg⟩ := partner_dir x0 goodg <;> rw [s] at crossg
    · have hit := signed_corner free ne.symm x0 ph sg crossh crossg
      exact mem_union_left _ (mem_union_left _ (root x x0 ph sg hit))
    · have hit := signed_corner free (show h≠-g by intro z; exact no (by simpa using congrArg Neg.neg z.symm)) x0 ph
        (by simpa [sub_eq_add_neg] using sg) (by simpa [missed_neg] using crossh) (by simpa [sub_eq_add_neg] using crossg)
      have z := root (x-g) sg (by simpa only [show x-g+h=x+h+ -g by abel] using hit) (by simpa using x0) (by simpa only [show x-g+h+g=x+h by abel] using ph)
      exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨_,z,by simp⟩))
    · have hit := signed_corner free no.symm x0 (by simpa [sub_eq_add_neg] using ph) sg
        (by simpa [sub_eq_add_neg] using crossh) (by simpa [missed_neg] using crossg)
      have z := root (x-h) ph (by simpa using x0) (by simpa [sub_eq_add_neg] using hit) (by simpa using sg)
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,z,by simp⟩))
    · have hit := signed_corner free (show -h≠-g by simpa using ne.symm) x0
        (by simpa [sub_eq_add_neg] using ph) (by simpa [sub_eq_add_neg] using sg)
        (by simpa [sub_eq_add_neg,missed_neg] using crossh) (by simpa [sub_eq_add_neg,missed_neg] using crossg)
      have z := root (x-h-g) (by simpa [sub_eq_add_neg] using hit)
        (by simpa only [show x-h-g+h=x-g by abel] using sg) (by simpa using ph)
        (by simpa only [show x-h-g+h+g=x by abel] using x0)
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,z,by abel⟩))
  have ce := (card_le_card cover).trans (card_union_le ..)
  have cq : Q.card ≤ 4*K.card := calc
    _ ≤ (K ∪ K.image (·+h)).card + (K.image (·+g) ∪ K.image (fun z=>z+h+g)).card := card_union_le ..
    _ ≤ _ := Nat.add_le_add (card_union_le ..) (card_union_le ..)
    _ ≤ _ := by
      have i₁ : (K.image (·+h)).card ≤ K.card := card_image_le
      have i₂ : (K.image (·+g)).card ≤ K.card := card_image_le
      have i₃ : (K.image (fun z=>z+h+g)).card ≤ K.card := card_image_le
      omega
  have cr : E.card ≤ 2*((missed A h).card+(missed A g).card) := calc
    _ ≤ (missed A h ∪ missed A g).card + ((missed A g).image (partner A h) ∪ (missed A h).image (partner A g)).card := card_union_le ..
    _ ≤ _ := Nat.add_le_add (card_union_le ..) (card_union_le ..)
    _ ≤ _ := by simp only [card_image_of_injective _ hrev.injective,card_image_of_injective _ grev.injective]; omega
  have := count_missed free nh
  have := count_missed free ng
  change _ ≤ _+4*K.card
  omega

/-- Both diagonals of every square give genuine popular differences in the
same source. In particular if both input overlaps exceed `3/8 + ε` of the
source, both diagonal overlaps exceed `2ε` of it. -/
theorem diagonal_overlaps {A : Finset G} (free : Free A) {h g : G} (nh : h≠0) (ng : g≠0)
    (ne : g≠h) (no : g≠-h) :
    4*(diffCount A h+diffCount A g) ≤ 3*A.card+4*min (diffCount A (h+g)) (diffCount A (h-g)) := by
  have hq : (lower (lower A h) g).card ≤ min (diffCount A (h+g)) (diffCount A (h-g)) := by
    apply le_min
    · apply card_le_card
      intro x hx
      obtain ⟨xa,xb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp xa).1,by simpa only [show x+(h+g)=x+g+h by abel] using (mem_filter.mp xb).2⟩
    · apply card_le_card_of_injOn (fun x=>x+g) _ (add_left_injective g).injOn
      intro x hx
      obtain ⟨xa,xb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp xb).1,by simpa only [show x+g+(h-g)=x+h by abel] using (mem_filter.mp xa).2⟩
  exact (squares_lower free nh ng ne no).trans (by omega)

/-- A Boolean cube in a cap has distinct subset sums. A collision between
words differing in the `g` position places the two opposite `g`-neighbors
of the collision in the source. -/
theorem cube_subset_sums {A H : Finset G} (free : Free A) (nz : ∀ g∈H, g≠0) {b : G}
    (cube : ∀ S : Finset G, S⊆H → b+∑g∈S,g ∈ A) {S T : Finset G}
    (ss : S⊆H) (ts : T⊆H) (eq : ∑g∈S,g = ∑g∈T,g) : S=T := by
  have sub (U V : Finset G) (us : U⊆H) (vs : V⊆H) (sum_eq : ∑g∈U,g = ∑g∈V,g) : U⊆V := by
    intro g hg
    by_contra gv
    let x := b+∑d∈U.erase g,d
    have xc : x∈A := cube _ ((erase_subset ..).trans us)
    have xm : x+g=b+∑d∈U,d := by dsimp [x]; rw [add_assoc,sum_erase_add _ _ hg]
    have xe : x+g+g=b+∑d∈insert g V,d := by rw [xm,sum_eq,sum_insert gv]; abel
    have xo : x+g∈A := xm ▸ cube _ us
    have xt : x+g+g∈A := xe ▸ cube _ (insert_subset (us hg) vs)
    exact nz g (us hg) (free _ _ xc xo xt)
  exact Subset.antisymm (sub S T ss ts eq) (sub T S ts ss eq.symm)

/-- If a shift misses at most `u` source vertices, every `m`-term subset
sum is distinct up to the explicit stability threshold. Consequently the
number of shifts with relative unmatched mass tending to zero is
subpolynomial in the size of a finite ambient group. -/
theorem choose_bound [Fintype G] (A P : Finset G) (free : Free A) (nz : ∀ g∈P,g≠0)
    (signs : ∀g∈P,-g∉P) (u m : ℕ) (few : ∀g∈P,(missed A g).card ≤ u)
    (safe : (∑j∈range (2*m),6^j)*u < A.card) : P.card.choose m ≤ Fintype.card G := by
  rw [←card_powersetCard]
  rw [←card_univ]
  apply card_le_card_of_injOn (fun S : Finset G => ∑g∈S,g) (fun _ _ => mem_univ _)
  intro S s T t eq
  obtain ⟨ss,sc⟩ := mem_powersetCard.mp s
  obtain ⟨ts,tc⟩ := mem_powersetCard.mp t
  let H := S∪T
  have sub : H⊆P := union_subset ss ts
  have small : H.card ≤ 2*m := (card_union_le S T).trans (by omega)
  obtain ⟨B,bc,sz⟩ := robust_cube A H free (fun g hg => nz g (sub hg))
    (fun g hg hneg => signs g (sub hg) (sub hneg)) u (fun g hg => few g (sub hg))
  have budget := Nat.mul_le_mul_right u (sum_le_sum_of_subset_of_nonneg (f:=fun j=>6^j)
    (range_mono small) (fun _ _ _ => Nat.zero_le _))
  have bn : B.Nonempty := by
    by_contra! empty
    simp [empty] at sz
    omega
  obtain ⟨b,hb⟩ := bn
  exact cube_subset_sums free (fun g hg => nz g (sub hg)) (bc b hb) subset_union_left subset_union_right eq

end Erdos142PerfectPeriods
