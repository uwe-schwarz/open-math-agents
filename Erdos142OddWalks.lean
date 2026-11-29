import Erdos142ParityLift

/-! A finite radius bound for the odd midpoint walks forced by loss of density. -/
namespace Erdos142General.ParityLift

open Finset SimpleGraph

namespace Radius

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- One ball in the graph restricted to the available vertices. -/
noncomputable def ball (S : Finset V) (x : V) : ℕ → Finset V := by
  classical
  exact fun
    | 0 => {x}
    | i+1 => ball S x i ∪ S.filter (fun z => ∃ y∈ball S x i, G.Adj y z)

theorem ball_sub (S : Finset V) {x : V} (hx : x∈S) (i : ℕ) : ball G S x i⊆S := by
  induction i with
  | zero => simpa [ball] using hx
  | succ i ih =>
    classical
    rw [ball]
    exact union_subset ih (filter_subset _ _)

theorem ball_mono (S : Finset V) (x : V) (i : ℕ) :
    ball G S x i⊆ball G S x (i+1) := by
  classical
  rw [ball]
  exact subset_union_left

theorem adj_in_next (S : Finset V) {x y z : V} {i : ℕ} (hy : y∈ball G S x i)
    (hz : z∈S) (edge : G.Adj y z) : z∈ball G S x (i+1) := by
  classical
  rw [ball]
  exact mem_union_right _ (mem_filter.mpr ⟨hz,y,hy,edge⟩)

private theorem walk_in_ball (S : Finset V) (x : V) (i : ℕ) {y : V}
    (hy : y∈ball G S x i) : ∃ w : G.Walk x y, w.length≤ i := by
  classical
  induction i generalizing y with
  | zero =>
    have ey : y=x := by simpa [ball] using hy
    subst y
    exact ⟨.nil,by simp⟩
  | succ i ih =>
    rw [ball] at hy
    rcases mem_union.mp hy with old|new
    · obtain ⟨w,hw⟩ := ih old
      exact ⟨w,by omega⟩
    · obtain ⟨_,z,hz,edge⟩ := mem_filter.mp new
      obtain ⟨w,hw⟩ := ih hz
      exact ⟨w.concat edge,by simpa using hw⟩

theorem small_boundary_of_ball_size (S : Finset V) (x : V) {R : ℕ} {q : ℝ}
    (hq : 1≤q) (size : ((ball G S x R).card:ℝ)<q^R) :
    ∃ i<R, ((ball G S x (i+1)).card:ℝ)≤q*(ball G S x i).card := by
  by_contra! grows
  have bound : ∀ j≤R, q^j≤((ball G S x j).card:ℝ) := by
    intro j
    induction j with
    | zero => simp [ball]
    | succ j ih =>
      intro hj
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans
        (grows j (by omega)).le
  exact (not_lt_of_ge (bound R (by rfl))) size

private def ProperOn (U : Finset V) (c : V → Fin 2) : Prop :=
  ∀ x∈U, ∀ y∈U, G.Adj x y → c x≠c y

private theorem color_ball {R : ℕ}
    (h : ∀ x (w : G.Walk x x), w.length≤2*R+1 → Even w.length)
    (S : Finset V) (x : V) {i : ℕ} (hi : i≤R) :
    ∃ c : V → Fin 2, ProperOn G (ball G S x i) c := by
  classical
  let w (y : V) (hy : y∈ball G S x i) := (walk_in_ball G S x i hy).choose
  let c (y : V) : Fin 2 := if hy : y∈ball G S x i then
    ⟨(w y hy).length%2,Nat.mod_lt _ (by decide)⟩ else 0
  refine ⟨c,?_⟩
  intro y hy z hz edge same
  have leY : (w y hy).length≤ i := (walk_in_ball G S x i hy).choose_spec
  have leZ : (w z hz).length≤ i := (walk_in_ball G S x i hz).choose_spec
  have par := congrArg Fin.val same
  simp [c,hy,hz] at par
  let loop := ((w y hy).concat edge).append (w z hz).reverse
  have len : loop.length=(w y hy).length+1+(w z hz).length := by simp [loop]
  obtain ⟨n,hn⟩ := h x loop (by omega)
  omega

/-- If every short closed walk is even, deleting a small fraction of the
vertices suffices to color the rest. The ball growth bound uses the size of S. -/
theorem almost_bipartite {R : ℕ} {q : ℝ} (hq : 1≤q)
    (h : ∀ x (w : G.Walk x x), w.length≤2*R+1 → Even w.length)
    (S : Finset V) (size : (S.card:ℝ)<q^R) :
    ∃ U⊆S, (S.card:ℝ)≤q*U.card ∧ ∃ c : V → Fin 2, ProperOn G U c := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨∅,by simp,by simp,fun _ => 0,by simp [ProperOn]⟩
    have localSize : ((ball G S x R).card:ℝ)<q^R :=
      lt_of_le_of_lt (by exact_mod_cast card_le_card (ball_sub G S hx R)) size
    obtain ⟨i,hi,cheap⟩ := small_boundary_of_ball_size G S x hq localSize
    let I := ball G S x i
    let O := ball G S x (i+1)
    let T := S\O
    have iO : I⊆O := ball_mono G S x i
    have oS : O⊆S := ball_sub G S hx _
    have tS : T⊆S := sdiff_subset
    have root (j : ℕ) : x∈ball G S x j := by
      induction j with
      | zero => simp [ball]
      | succ j hj => exact ball_mono G S x j hj
    have proper : T ⊂ S := ssubset_iff_of_subset tS |>.mpr
      ⟨x,hx,fun ht => (mem_sdiff.mp ht).2 (root _)⟩
    have smallT : (T.card:ℝ)<q^R :=
      lt_of_le_of_lt (by exact_mod_cast card_le_card tS) size
    obtain ⟨U,uT,ratio,c,valid⟩ := ih T proper smallT
    obtain ⟨b,validBall⟩ := color_ball G h S x hi.le
    have sep : Disjoint I U := disjoint_left.mpr fun _ hy hu =>
      (mem_sdiff.mp (uT hu)).2 (iO hy)
    have noedge {y z : V} (hy : y∈I) (hz : z∈U) : ¬G.Adj y z := fun edge =>
      (mem_sdiff.mp (uT hz)).2 (adj_in_next G S hy (tS (uT hz)) edge)
    refine ⟨I∪U,union_subset (iO.trans oS) (uT.trans tS),?_,
      fun y => if y∈I then b y else c y,?_⟩
    · have count : S.card=T.card+O.card := (card_sdiff_add_card_eq_card oS).symm
      rw [count,card_union_of_disjoint sep]
      push_cast
      change (O.card:ℝ)≤q*I.card at cheap
      linarith
    · intro y hy z hz edge
      rcases mem_union.mp hy with yi|yu <;> rcases mem_union.mp hz with zi|zu
      · simpa [yi,zi] using validBall y yi z zi edge
      · exact (noedge yi zu edge).elim
      · exact (noedge zi yu edge.symm).elim
      · have yout : y∉I := fun h => disjoint_left.mp sep h yu
        have zout : z∉I := fun h => disjoint_left.mp sep h zu
        simpa [yout,zout] using valid y yu z zu edge

end Radius

private theorem short_of_bound {d R : ℕ} {T : ℝ}
    (bound : ∀ U : Finset (ZMod d), (midpointGraph U).IsBipartite → (U.card:ℝ)≤T)
    (B : Finset (ZMod d)) {q : ℝ} (hq : 1≤q) (size : (B.card:ℝ)<q^R)
    (drop : q*T<B.card) :
    ∃ (x : ZMod d) (w : (midpointGraph B).Walk x x), w.length≤2*R+1 ∧ Odd w.length := by
  by_contra! even
  obtain ⟨U,sub,ratio,c,valid⟩ := Radius.almost_bipartite (midpointGraph B) hq even B size
  have bip : (midpointGraph U).IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    rintro x z ⟨hx,hz,ne,y,hy,mid⟩
    exact valid x hx z hz ⟨sub hx,sub hz,ne,y,sub hy,mid⟩
  linarith only [mul_le_mul_of_nonneg_left (bound U bip) (by linarith : 0≤q),ratio,drop]

private theorem rho_bound {d : ℕ} [NeZero d] (cop : Nat.Coprime 2 d) (U : Finset (ZMod d))
    (bip : (midpointGraph U).IsBipartite) : (U.card:ℝ)≤2*d*Periodic.rho 3 d := by
  have hd : 0<d := NeZero.pos d
  have den : 0<2*(d:ℝ) := by positivity
  simpa only [mul_comm (Periodic.rho 3 d)] using
    (div_le_iff₀ den).mp (density_of_bipartite cop U bip)

/-- A fixed relative loss forces an odd midpoint walk of logarithmic length. -/
theorem short_odd_walk {d R : ℕ} [NeZero d] (cop : Nat.Coprime 2 d) (B : Finset (ZMod d))
    {q : ℝ} (hq : 1≤q) (size : (B.card:ℝ)<q^R)
    (drop : q*(2*d*Periodic.rho 3 d)<B.card) :
    ∃ (x : ZMod d) (w : (midpointGraph B).Walk x x), w.length≤2*R+1 ∧ Odd w.length :=
  short_of_bound (rho_bound cop) B hq size drop

private theorem midpointGraph_mono {d : ℕ} {B C : Finset (ZMod d)} (sub : B⊆C) :
    midpointGraph B≤midpointGraph C := by
  rintro x z ⟨hx,hz,ne,y,hy,eq⟩
  exact ⟨sub hx,sub hz,ne,y,sub hy,eq⟩

/-- Retain both the vertices of a walk and one midpoint witnessing each edge. -/
private theorem supported {d : ℕ} {B : Finset (ZMod d)} {x z : ZMod d}
    (w : (midpointGraph B).Walk x z) (hx : x∈B) :
    ∃ U⊆B, x∈U ∧ z∈U ∧ U.card≤2*w.length+1 ∧
      ∃ v : (midpointGraph U).Walk x z, v.length=w.length := by
  classical
  induction w with
  | @nil a => exact ⟨{a},by simpa using hx,by simp,by simp,by simp,.nil,rfl⟩
  | @cons a b z edge rest ih =>
    have hb := edge.2.1
    obtain ⟨m,hm,mid⟩ := edge.2.2.2
    obtain ⟨T,ts,bt,zt,size,v,hv⟩ := ih hb
    let U := insert a (insert m T)
    have tU : T⊆U := fun _ ht => mem_insert_of_mem (mem_insert_of_mem ht)
    have au : a∈U := by simp [U]
    have mu : m∈U := by simp [U]
    have edge' : (midpointGraph U).Adj a b := ⟨au,tU bt,edge.2.2.1,m,mu,mid⟩
    refine ⟨U,?_,au,tU zt,?_,.cons edge' (v.mapLe (midpointGraph_mono tU)),?_⟩
    · exact insert_subset hx (insert_subset hm ts)
    · have sz := card_insert_le a (insert m T)
      have sz' := card_insert_le m T
      simp only [Walk.length_cons]
      change (insert a (insert m T)).card≤_
      omega
    · simp [hv]

/-- The support of each odd walk contains its edge midpoints, and different
walks use disjoint supports. -/
def WitnessFamily {d : ℕ} (B : Finset (ZMod d)) (R : ℕ) (F : Finset (Finset (ZMod d))) : Prop :=
  (∀ U∈F, U⊆B ∧ U.card≤4*R+3 ∧ ∃ (x : ZMod d) (w : (midpointGraph U).Walk x x),
    w.length≤2*R+1 ∧ Odd w.length) ∧ (∀ U∈F, ∀ V∈F, U≠V → Disjoint U V)

/-- A cap bound controls the number of disjoint obstructions on any support. -/
theorem packing_bound {d R : ℕ} {T q : ℝ}
    (capBound : ∀ U : Finset (ZMod d), (midpointGraph U).IsBipartite → (U.card:ℝ)≤T)
    (hq : 1≤q) (B : Finset (ZMod d)) (size : (B.card:ℝ)<q^R) :
    ∃ F, WitnessFamily B R F ∧ (B.card:ℝ)≤q*T+(4*R+3)*F.card := by
  classical
  induction B using Finset.strongInduction with
  | H B ih =>
    by_cases easy : (B.card:ℝ)≤q*T
    · exact ⟨∅,by simp [WitnessFamily],by simpa using easy⟩
    obtain ⟨x,w,short,ho⟩ := short_of_bound capBound B hq size (lt_of_not_ge easy)
    have hx : x∈B := by
      cases w with
      | nil => simp at ho
      | cons edge _ => exact edge.1
    obtain ⟨U,ub,xu,_,usz,v,eq⟩ := supported w hx
    let rem := B\U
    have proper : rem ⊂ B := (ssubset_iff_of_subset (sdiff_subset : rem⊆B)).mpr
      ⟨x,hx,fun ht => (mem_sdiff.mp ht).2 xu⟩
    obtain ⟨F,⟨good,dis⟩,bound⟩ := ih rem proper (lt_of_le_of_lt
      (by exact_mod_cast card_le_card proper.subset) size)
    have sep {V : Finset (ZMod d)} (hv : V∈F) : Disjoint U V := disjoint_left.mpr
      (fun y yu yv => (mem_sdiff.mp ((good V hv).1 yv)).2 yu)
    have fresh : U∉F := fun hu => disjoint_left.mp (sep hu) xu xu
    have uc : U.card≤4*R+3 := by omega
    refine ⟨insert U F,⟨?_,?_⟩,?_⟩
    · intro V hv
      rcases mem_insert.mp hv with rfl|old
      · exact ⟨ub,uc,x,v,eq ▸ short,eq ▸ ho⟩
      · exact ⟨(good _ old).1.trans sdiff_subset,(good _ old).2⟩
    · intro V hv W hw hne
      rcases mem_insert.mp hv with ev|oldV
      · subst V
        rcases mem_insert.mp hw with ew|oldW
        · exact (hne ew.symm).elim
        · exact sep oldW
      · rcases mem_insert.mp hw with ew|oldW
        · subst W
          exact (sep oldV).symm
        · exact dis _ oldV _ oldW hne
    · rw [card_insert_of_notMem fresh]
      have total : B.card=rem.card+U.card := (card_sdiff_add_card_eq_card ub).symm
      have ureal : (U.card:ℝ)≤4*(R:ℝ)+3 := by exact_mod_cast uc
      rw [total]
      push_cast
      linarith

/-- The periodic density bounds the total site loss under all successive removals. -/
theorem disjoint_odd_witnesses {d R : ℕ} [NeZero d] (cop : Nat.Coprime 2 d)
    {q : ℝ} (hq : 1≤q) (B : Finset (ZMod d)) (size : (B.card:ℝ)<q^R) :
    ∃ F, WitnessFamily B R F ∧ (B.card:ℝ)≤q*(2*d*Periodic.rho 3 d)+(4*R+3)*F.card :=
  packing_bound (rho_bound cop) hq B size

end Erdos142General.ParityLift
