import Erdos142DirectionSupport
import Erdos142FoldTransfer

/-! A quantitative alternative at every length between a cyclic progression
core of the source and a sparse ordinary lift of its remaining sites. -/
namespace Erdos142SparsePeriodic
open Finset Erdos142DirectionSupport
open scoped Classical
variable {q : ℕ} [NeZero q]

/-- Ordered nonzero-step progressions, including both orientations. -/
def cyclic (k : ℕ) (S : Finset (ZMod q)) : Finset (ZMod q × ZMod q) :=
  univ.filter (fun w => w.2≠0 ∧ ∀j∈range k,w.1+(j:ZMod q)*w.2∈S)

def hit (k : ℕ) (w : ZMod q × ZMod q) (x : ZMod q) : Prop :=
  ∃j∈range k,w.1+(j:ZMod q)*w.2=x

instance (k : ℕ) (w : ZMod q × ZMod q) (x : ZMod q) : Decidable (hit k w x) :=
  inferInstanceAs (Decidable (∃j∈range k,w.1+(j:ZMod q)*w.2=x))

def degree (k : ℕ) (S : Finset (ZMod q)) (x : ZMod q) :=
  ((cyclic k S).filter fun w => hit k w x).card

private theorem mono (k : ℕ) {S T : Finset (ZMod q)} (sub : S⊆T) : cyclic k S⊆cyclic k T := by
  intro w hw
  obtain ⟨_,nz,terms⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem_univ _,nz,fun i hi => sub (terms i hi)⟩

private theorem erasure (k : ℕ) (S : Finset (ZMod q)) (x : ZMod q) :
    (cyclic k (S.erase x)).card+degree k S x=(cyclic k S).card := by
  classical
  have e : cyclic k (S.erase x)=(cyclic k S).filter (fun w => ¬hit k w x) := by
    ext w
    simp only [cyclic,hit,mem_filter,mem_univ,true_and,mem_erase,not_exists,not_and]
    constructor
    · rintro ⟨nz,sites⟩
      exact ⟨⟨nz,fun j hj=>(sites j hj).2⟩,fun j hj=>(sites j hj).1⟩
    · rintro ⟨⟨nz,sites⟩,miss⟩
      exact ⟨nz,fun j hj => ⟨miss j hj,sites j hj⟩⟩
  rw [e,degree,add_comm]
  exact card_filter_add_card_filter_not ..

/-- The deletion algorithm leaves a core of minimum incidence D. Its
complement induces at most D edges per deleted vertex. -/
theorem core {k : ℕ} (hk : 0<k) (D : ℕ) (S : Finset (ZMod q)) :
    ∃ C⊆S, (∀x∈C,D≤degree k C x) ∧ (cyclic k (S\C)).card≤D*(S.card-C.card) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases done : ∀x∈S,D≤degree k S x
    · have empty : cyclic k (∅ : Finset (ZMod q))=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        exact notMem_empty _ ((mem_filter.mp hw).2.2 0 (mem_range.mpr hk))
      exact ⟨S,Subset.rfl,done,by simp [empty]⟩
    · push Not at done
      obtain ⟨x,hx,low⟩ := done
      obtain ⟨C,Csub,high,cost⟩ := ih (S.erase x) (erase_ssubset hx)
      refine ⟨C,Csub.trans (erase_subset ..),high,?_⟩
      have er : (S\C).erase x=(S.erase x)\C := by ext y; simp; tauto
      have size := erasure k (S\C) x
      rw [er] at size
      have paid : degree k (S\C) x≤degree k S x :=
        card_le_card <| filter_subset_filter _ (mono k sdiff_subset)
      have sz := card_erase_add_one hx
      have inside := card_le_card Csub
      rw [show S.card-C.card=((S.erase x).card-C.card)+1 by omega,Nat.mul_add_one]
      omega

/-- One phase of the ordinary interval sees at least its mean cardinality. -/
theorem dense_phase (L : ℕ) (S : Finset (ZMod q)) :
    ∃b : ZMod q, L*S.card≤q*((range L).filter (fun i : ℕ => b+(i:ZMod q)∈S)).card := by
  classical
  let W (b : ZMod q) := (range L).filter (fun i : ℕ => b+(i:ZMod q)∈S)
  obtain ⟨v,_,maximal⟩ := univ.exists_max_image (fun b=>(W b).card) univ_nonempty
  have shift (i : ℕ) : (∑b : ZMod q, if b+(i:ZMod q)∈S then 1 else 0)=S.card := by
    have h := Equiv.sum_comp (Equiv.addRight (i:ZMod q)) (fun b => if b∈S then 1 else (0:ℕ))
    change (∑b : ZMod q, if b+(i:ZMod q)∈S then 1 else 0)=(∑b : ZMod q,if b∈S then 1 else 0) at h
    simpa using h
  refine ⟨v,?_⟩
  calc
    L*S.card = ∑i∈range L, ∑b : ZMod q,if b+(i:ZMod q)∈S then 1 else 0 := by simp [shift]
    _ = ∑b : ZMod q,(W b).card := by rw [sum_comm]; simp [W]
    _ ≤ ∑_b : ZMod q,(W v).card := sum_le_sum (fun b hb => maximal b hb)
    _ = q*(W v).card := by simp [ZMod.card]

/-- If every positive interval step is shorter than the period, a positive
ordinary progression has at most m possible starting lifts for each residue
pair, simultaneously for every phase. -/
theorem count {k L m : ℕ} (hk : 2≤k) (length : L ≤ m * q) (nowrap : L≤(k-1)*q)
    (S : Finset (ZMod q)) (b : ZMod q) :
    (progressions k L ((range L).filter (fun i : ℕ => b+(i:ZMod q)∈S))).card ≤ m*(cyclic k S).card := by
  classical
  let B := (range L).filter (fun i : ℕ => b+(i:ZMod q)∈S)
  let F := progressions k L B
  let key (w : ℕ×ℕ) : ℕ × (ZMod q × ZMod q) := (w.1/q,b+w.1,w.2)
  have short (w : ℕ×ℕ) (hw : w∈F) : w.2<q := by
    have last := (mem_filter.mp hw).2.2 (k-1) (mem_range.mpr (by omega))
    have stop := mem_range.mp (mem_filter.mp last).1
    by_contra! long
    have z := Nat.mul_le_mul_left (k-1) long
    omega
  have sub : F.image key⊆range m ×ˢ cyclic k S := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    have sw := short w hw
    obtain ⟨inL,positive,terms⟩ := mem_filter.mp hw
    have start := mem_range.mp (mem_product.mp inL).1
    have quotient := (Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr (start.trans_le length)
    have nz : (w.2:ZMod q)≠0 := by
      intro eqn
      have eqVal := congrArg ZMod.val eqn
      rw [ZMod.val_natCast_of_lt sw,ZMod.val_zero] at eqVal
      omega
    change (w.1/q,b+(w.1:ZMod q),(w.2:ZMod q))∈range m ×ˢ cyclic k S
    refine mem_product.mpr ⟨mem_range.mpr quotient,mem_filter.mpr ⟨mem_univ _,nz,?_⟩⟩
    intro j hj
    have site := (mem_filter.mp (terms j hj)).2
    simpa [Nat.cast_add,Nat.cast_mul,add_assoc,key] using site
  have inj : Set.InjOn key (↑F) := by
    intro w hw v hv eqn
    have quot := congrArg Prod.fst eqn
    have bases := congrArg (fun u : ℕ × (ZMod q × ZMod q) => u.2.1) eqn
    have steps := congrArg (fun u : ℕ × (ZMod q × ZMod q) => u.2.2) eqn
    change w.1/q=v.1/q at quot
    change b+(w.1:ZMod q)=b+(v.1:ZMod q) at bases
    change (w.2:ZMod q)=(v.2:ZMod q) at steps
    have rem := congrArg ZMod.val (add_left_cancel bases)
    simp only [ZMod.val_natCast] at rem
    have da := Nat.div_add_mod w.1 q
    have db := Nat.div_add_mod v.1 q
    rw [quot,rem] at da
    have ds := congrArg ZMod.val steps
    rw [ZMod.val_natCast_of_lt (short w hw),ZMod.val_natCast_of_lt (short v hv)] at ds
    exact Prod.ext (da.symm.trans db) ds
  simpa only [card_image_of_injOn inj,card_product,card_range] using card_le_card sub

/-- Every small cyclic core of a source gives a dense sparse ordinary set
at the prescribed interval length. All parameters and counts are finite. -/
theorem alternative {k L m : ℕ} (hk : 2≤k) (length : L ≤ m * q)
    (nowrap : L≤(k-1)*q) (D : ℕ) (S : Finset (ZMod q)) :
    ∃ C⊆S, (∀x∈C,D≤degree k C x) ∧ ∃B⊆range L,
      L*(S.card-C.card)≤q*B.card ∧ (progressions k L B).card ≤ m*D*(S.card-C.card) := by
  classical
  obtain ⟨C,sub,high,cost⟩ := core (by omega : 0<k) D S
  obtain ⟨b,large⟩ := dense_phase L (S\C)
  refine ⟨C,sub,high,(range L).filter (fun i : ℕ => b+(i:ZMod q)∈S\C),filter_subset ..,?_,?_⟩
  · simpa [card_sdiff_of_subset sub] using large
  · exact (count hk length nowrap (S\C) b).trans
      ((Nat.mul_le_mul_left m cost).trans_eq (by ring))

end Erdos142SparsePeriodic
