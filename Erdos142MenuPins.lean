import Erdos142SparsePins

/-! Plant one disjoint adverse configuration for each member of a finite
family in one nearly maximal progression-free interval set. -/
noncomputable section
namespace Erdos142MenuPins
open Finset Erdos142General Erdos142AffinePairs Erdos142SparsePins
open scoped Classical

/-- One family of candidate obstructions. Vertex loads control conflicts
involving two old pins; affine-pair loads control those involving one. -/
structure Candidates (N k width pt pair : ℕ) where
  family : Finset (Finset ℕ)
  inside : ∀T∈family,T⊆range N
  size : ∀T∈family,T.card≤width
  free : ∀T∈family,APFree k T
  vertex : ∀z,(family.filter fun T=>z∈T).card≤pt
  anchored : ∀p,∀R∈rules {p},(family.filter fun T=>∃x∈T,∃y∈T,R.hits x y).card≤pair

private theorem one {N k width pt pair : ℕ} (hk : 3≤k) (C:Candidates N k width pt pair)
    (P : Finset ℕ) (ok:APFree k P)
    (room : 2*P.card^2*pt+2*P.card*pair<C.family.card) :
    ∃T∈C.family, Disjoint P T ∧ APFree k (P∪T) := by
  classical
  let single (z:ℕ) := C.family.filter fun T=>z∈T
  let dual (R:Rule) := C.family.filter fun T=>∃x∈T,∃y∈T,R.hits x y
  let bad₁ := (holes P).biUnion single
  let bad₂ := (rules P).biUnion dual
  have pt_cost : bad₁.card≤2*P.card^2*pt := by
    calc
      _ ≤ ∑z∈holes P,(single z).card := card_biUnion_le
      _ ≤ ∑_z∈holes P,pt := sum_le_sum (fun z _=>C.vertex z)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right pt (holes_card P)
  have pair_cost : bad₂.card≤2*P.card*pair := by
    have charge (R:Rule) (mem:R∈rules P) : (dual R).card≤pair := by
      rcases mem_union.mp mem with a|b
      · obtain ⟨p,_,rfl⟩ := mem_image.mp a
        exact C.anchored p _ (mem_union_left _ (mem_image_of_mem anchor (mem_singleton_self p)))
      · obtain ⟨p,_,rfl⟩ := mem_image.mp b
        exact C.anchored p _ (mem_union_right _ (mem_image_of_mem midpointRule (mem_singleton_self p)))
    calc
      _ ≤ ∑R∈rules P,(dual R).card := card_biUnion_le
      _ ≤ ∑_R∈rules P,pair := sum_le_sum charge
      _ ≤ _ := by simpa using Nat.mul_le_mul_right pair (rules_card P)
  have few := ((card_union_le bad₁ bad₂).trans (Nat.add_le_add pt_cost pair_cost)).trans_lt room
  obtain ⟨T,inT,out⟩ := not_subset.mp (fun incl=>few.not_ge (card_le_card incl))
  have clean {z} (hz:z∈T) (h:z∈holes P) : False := out (mem_union_left _
    (mem_biUnion.mpr ⟨z,h,mem_filter.mpr ⟨inT,hz⟩⟩))
  have dis : Disjoint P T := by
    apply disjoint_left.mpr
    intro z zp zt
    exact clean zt (mem_union_right _ (mem_image.mpr ⟨(z,z),mem_product.mpr ⟨zp,zp⟩,by dsimp;omega⟩))
  refine ⟨T,inT,dis,adjoin hk ok (C.free T inT) (fun R hR x hx y hy e=>?_) (fun _ hz=>clean hz)⟩
  exact out (mem_union_right _ (mem_biUnion.mpr ⟨R,hR,mem_filter.mpr ⟨inT,x,hx,y,hy,e⟩⟩))

/-- Select a small disjoint pin set in every family. The support of all
chosen configurations is itself progression-free. -/
theorem choose {N k width pt pair J : ℕ} (hk:3≤k) {ι:Type*} [DecidableEq ι] (I:Finset ι)
    (size:I.card≤J) (C : ι→Candidates N k width pt pair)
    (room:∀i∈I,2*(width*J)^2*pt+2*(width*J)*pair<(C i).family.card) :
    ∃P⊆range N,APFree k P ∧ P.card≤width*I.card ∧ ∃pick:ι→Finset ℕ,
      (∀i∈I,pick i∈(C i).family ∧ pick i⊆P) ∧ (↑I : Set ι).PairwiseDisjoint pick := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,fun a d h=>(notMem_empty _ (h 0 (by omega))).elim,
      by simp,fun _=>∅,by simp,by simp⟩
  | @insert i I out ih =>
    have sc := card_insert_of_notMem out
    have incl : ∀j∈I,j∈insert i I := fun _=>mem_insert_of_mem
    obtain ⟨P,pfit,pfree,pwidth,pk,take,dis⟩ := ih (by rw [sc] at size;omega) (fun j hj=>room j (incl j hj))
    have lim : P.card≤width*J := pwidth.trans (Nat.mul_le_mul_left _ (by rw [sc] at size;omega))
    have cost : 2*P.card^2*pt+2*P.card*pair<(C i).family.card := by
      apply lt_of_le_of_lt _ (room i (mem_insert_self ..))
      gcongr
    obtain ⟨T,mem,disT,merged⟩ := one hk (C i) P pfree cost
    let q (j:ι) := if j=i then T else pk j
    have ts : T.card≤width := (C i).size _ mem
    refine ⟨P∪T,union_subset pfit ((C i).inside _ mem),merged,?_,q,?_,?_⟩
    · rw [sc,Nat.mul_add,Nat.mul_one]
      exact (card_union_le ..).trans (Nat.add_le_add pwidth ts)
    · intro j hj
      rcases mem_insert.mp hj with rfl|old
      · simpa [q] using And.intro mem (subset_union_right (s₁:=P) (s₂:=T))
      · have e : j≠i := fun eq=>out (eq ▸ old)
        simpa only [q,ite_eq_right e] using And.intro (take j old).1 ((take j old).2.trans (subset_union_left (s₂:=T)))
    · intro a ha b hb ne
      change Disjoint (q a) (q b)
      change a∈insert i I at ha
      change b∈insert i I at hb
      by_cases ai:a=i
      · subst a
        have bm := (mem_insert.mp hb).resolve_left ne.symm
        simpa [q,ne.symm] using disT.symm.mono_right (take b bm).2
      by_cases bi:b=i
      · subst b
        have am := (mem_insert.mp ha).resolve_left ne
        simpa [q,ne] using disT.mono_left (take a am).2
      simpa [q,ai,bi] using (show Disjoint (pk a) (pk b) from dis ((mem_insert.mp ha).resolve_left ai)
        ((mem_insert.mp hb).resolve_left bi) ne)

/-- One near-extremizer contains every chosen witness. Repeated copies of
a candidate family in I force that many vertex-disjoint obstructions. -/
theorem near_maximizer {N k width pt pair j : ℕ} (hk:3≤k) {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (C:ι→Candidates N k width pt pair)
    (room:∀i∈I,2*(width*I.card)^2*pt+2*(width*I.card)*pair<(C i).family.card)
    (budget:3^j*(2*(width*I.card)*r k N+2*(width*I.card)^2)≤N) :
    ∃A⊆range N,APFree k A ∧ 2^j*(r k N-A.card)≤2*r k N ∧ ∃pick:ι→Finset ℕ,
      (∀i∈I,pick i∈(C i).family ∧ pick i⊆A) ∧ (↑I : Set ι).PairwiseDisjoint pick := by
  obtain ⟨P,fit,free,sz,pick,hs,dis⟩ := choose hk I le_rfl C room
  obtain ⟨D,df,_,af,loss⟩ := scaled hk N j P ∅ free (by simp only [card_empty,add_zero];apply le_trans _ budget;gcongr)
  refine ⟨P∪D,union_subset fit (df.trans sdiff_subset),af,?_,pick,fun i hi=>
    ⟨(hs i hi).1,(hs i hi).2.trans subset_union_left⟩,dis⟩
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (card_le_card (subset_union_right (s₁:=P) (s₂:=D))) _)).trans loss

private theorem load {τ ι : Type*} [DecidableEq τ] [DecidableEq ι] (S:Finset τ) (J:Finset ι)
    (emit:τ→Finset ℕ) (test:Finset ℕ→Prop) [DecidablePred test]
    (hit:ι→τ→Prop) [∀i,DecidablePred (hit i)]
    (cover:∀t∈S,test (emit t)→∃i∈J,hit i t) (thin:∀i∈J,(S.filter (hit i)).card≤1) :
    ((S.image emit).filter test).card≤J.card := by
  let F (i:ι) := (S.filter (hit i)).image emit
  have sub : (S.image emit).filter test⊆J.biUnion F := by
    intro T good
    obtain ⟨im,pass⟩ := mem_filter.mp good
    obtain ⟨t,hs,rfl⟩ := mem_image.mp im
    obtain ⟨i,hi,ht⟩ := cover t hs pass
    exact mem_biUnion.mpr ⟨i,hi,mem_image_of_mem emit (mem_filter.mpr ⟨hs,ht⟩)⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑i∈J,(F i).card := card_biUnion_le
    _ ≤ ∑_i∈J,1 := sum_le_sum (fun i hi=>card_image_le.trans (thin i hi))
    _ = _ := by simp

/-- A single affine parameter suffices for each obstruction family.
Slopes forbid stationary vertices and stationary midpoint or endpoint
completions. The number of parameters can exceed the number of distinct
supports by a factor at most the support width. -/
theorem affine_candidates {k N width : ℕ} (wp:0<width) (S:Finset ℕ)
    (E:Fin width→ℕ→ℕ) (a c:Fin width→ℤ)
    (model:∀t∈S,∀i,(E i t:ℤ)=c i+a i*t)
    (single:∀i,a i≠0) (paired:∀i j,2*a i-a j≠0 ∧ a i+a j≠0)
    (inside:∀t∈S,∀i,E i t<N) (free:∀t∈S,APFree k (univ.image (fun i=>E i t))) :
    ∃C:Candidates N k width width (width^2),
      C.family=S.image (fun t=>univ.image (fun i=>E i t)) ∧ S.card≤width*C.family.card := by
  classical
  let emit (t:ℕ) := univ.image (fun i=>E i t)
  have inj (i:Fin width) : Set.InjOn (E i) (S:Set ℕ) := by
    intro t ht u hu eq
    have z := congrArg (fun z:ℕ=>(z:ℤ)) eq
    rw [model t ht,model u hu] at z
    have eqn : a i*((t:ℤ)-u)=0 := by linear_combination z
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left (single i))
  have vertex (z:ℕ) : ((S.image emit).filter (fun T=>z∈T)).card≤width := by
    have h := load S (univ:Finset (Fin width)) emit (fun T=>z∈T) (fun i t=>E i t=z)
      (fun t _ e=>mem_image.mp e) (fun i _=>card_le_one.mpr (fun t ht u hu=>
        inj i (mem_filter.mp ht).1 (mem_filter.mp hu).1 ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm)))
    simpa using h
  have dual (p:ℕ) (R:Rule) (hr:R∈rules {p}) :
      ((S.image emit).filter fun T=>∃x∈T,∃y∈T,R.hits x y).card≤width^2 := by
    have slope (i j:Fin width) : R.a*a i+R.b*a j≠0 := by
      have rs : R=anchor p ∨ R=midpointRule p := by simpa [rules] using hr
      rcases rs with rfl|rfl
      · simpa [anchor,sub_eq_add_neg] using (paired i j).1
      · simpa [midpointRule] using (paired i j).2
    let H (ij:Fin width×Fin width) (t:ℕ) := R.hits (E ij.1 t) (E ij.2 t)
    have thin (ij:Fin width×Fin width) : (S.filter (H ij)).card≤1 := by
      apply card_le_one.mpr
      intro t ht u hu
      obtain ⟨st,eqt⟩ := mem_filter.mp ht
      obtain ⟨su,equ⟩ := mem_filter.mp hu
      dsimp [H,Rule.hits] at eqt equ
      simp only [model t st,model u su] at eqt equ
      have eq : (R.a*a ij.1+R.b*a ij.2)*((t:ℤ)-u)=0 := by linear_combination eqt-equ
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (slope ij.1 ij.2))
    have h := load S (univ:Finset (Fin width×Fin width)) emit
      (fun T=>∃x∈T,∃y∈T,R.hits x y) H (fun t _ pass=>by
        obtain ⟨x,hx,y,hy,eq⟩ := pass
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        obtain ⟨j,_,rfl⟩ := mem_image.mp hy
        exact ⟨(i,j),mem_univ _,eq⟩) (fun ij _=>thin ij)
    simpa [sq] using h
  have card (t:ℕ) : (emit t).card≤width := by simpa [emit] using
    (card_image_le (s:=univ) (f:=fun i=>E i t))
  let C : Candidates N k width width (width^2) := {
    family := S.image emit
    inside := fun T h=>by
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (inside t ht i)
    size := fun T h=>by obtain ⟨t,_,rfl⟩ := mem_image.mp h;exact card t
    free := fun T h=>by obtain ⟨t,ht,rfl⟩ := mem_image.mp h;exact free t ht
    vertex := vertex
    anchored := dual }
  refine ⟨C,rfl,?_⟩
  let i : Fin width := ⟨0,wp⟩
  have rows (T:Finset ℕ) (ht:T∈S.image emit) : (S.filter (fun t=>emit t=T)).card≤width := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp ht
    apply le_trans _ (card u)
    apply card_le_card_of_injOn (E i) (fun t ht=>?_) (fun t ht u hu e=>
      inj i (mem_filter.mp ht).1 (mem_filter.mp hu).1 e)
    rw [←(mem_filter.mp ht).2]
    exact mem_image_of_mem _ (mem_univ i)
  calc
    _ = ∑T∈S.image emit,(S.filter (fun t=>emit t=T)).card := card_eq_sum_card_fiberwise (fun t ht=>mem_image_of_mem emit ht)
    _ ≤ ∑_T∈S.image emit,width := sum_le_sum rows
    _ = _ := by simp [C,mul_comm]

/-- Disjoint witnesses give a deletion lower bound for any rule whose
obstructions survive whenever all their sites survive. -/
theorem repair_cost {ι:Type*} (I:Finset ι) (pick:ι→Finset ℕ) (A X:Finset ℕ)
    (inside:∀i∈I,pick i⊆A) (dis:(↑I:Set ι).PairwiseDisjoint pick)
    (kills:∀i∈I,¬pick i⊆A\X) : I.card≤X.card := by
  classical
  have take (i:I) : ∃x∈pick i,x∈X := by
    obtain ⟨x,hx,out⟩ := not_subset.mp (kills i i.property)
    exact ⟨x,hx,by by_contra nx;exact out (mem_sdiff.mpr ⟨inside i i.property hx,nx⟩)⟩
  choose f hf inX using take
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have ij : i.val≠j.val := fun e=>ne (Subtype.ext e)
    exact disjoint_left.mp (dis i.property j.property ij) (hf i) (eq ▸ hf j)
  simpa using card_le_card_of_injOn f (s:=univ) (t:=X) (fun i _=>inX i) inj.injOn

end Erdos142MenuPins
