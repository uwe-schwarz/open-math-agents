import Erdos142GeneralPacking

/-! Executable matching deletion and upper/lower extremal certificates over
an arbitrary covering family of containers. -/
namespace Erdos142SparseGreedy
open Finset Erdos142General

/-- Greedily remove all vertices of a surviving edge, in the listed order. -/
def prune (edges : List (Finset ℕ)) (V : Finset ℕ) : Finset ℕ :=
  match edges with
  | [] => V
  | e :: tail => prune tail (if e⊆V then V\e else V)

theorem prune_subset (edges : List (Finset ℕ)) (V : Finset ℕ) : prune edges V⊆V := by
  induction edges generalizing V with
  | nil => exact Subset.rfl
  | cons e tail ih =>
    simp only [prune]
    split
    · exact (ih _).trans sdiff_subset
    · exact ih _

theorem prune_avoids {edges : List (Finset ℕ)} (nonempty : ∀e∈edges, e.Nonempty)
    (V : Finset ℕ) : ∀e∈edges, ¬e⊆prune edges V := by
  induction edges generalizing V with
  | nil => simp
  | cons e tail ih =>
    intro f hf
    have ht (g) (hg : g∈tail) := nonempty g (List.mem_cons_of_mem _ hg)
    rcases List.mem_cons.mp hf with rfl|htail
    · intro sub
      have inc := sub.trans (prune_subset (f::tail) V)
      obtain ⟨x,hx⟩ := nonempty f (List.mem_cons_self ..)
      simp only [prune,ite_eq_left inc] at sub
      exact (mem_sdiff.mp (prune_subset tail (V\f) (sub hx))).2 hx
    · exact ih ht _ f htail

/-- If the reference set avoids every edge, each deletion spends one
distinct vertex outside it. -/
theorem prune_budget (k : ℕ) {edges : List (Finset ℕ)} {A : Finset ℕ}
    (size : ∀e∈edges, e.card≤k) (avoids : ∀e∈edges, ¬e⊆A) (V : Finset ℕ) :
    V.card≤(prune edges V).card+k*(V\A).card := by
  induction edges generalizing V with
  | nil => simp [prune]
  | cons e tail ih =>
    have st (f) (hf : f∈tail) := size f (List.mem_cons_of_mem _ hf)
    have av (f) (hf : f∈tail) := avoids f (List.mem_cons_of_mem _ hf)
    by_cases he : e⊆V
    · obtain ⟨x,hx,hA⟩ := not_subset.mp (avoids e (List.mem_cons_self ..))
      have sub : (V\e)\A⊆V\A := fun _ hz => mem_sdiff.mpr
        ⟨(mem_sdiff.mp (mem_sdiff.mp hz).1).1,(mem_sdiff.mp hz).2⟩
      have lt : ((V\e)\A).card<(V\A).card := Finset.card_lt_card <|
        Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eqn => by
          have hm : x∈(V\e)\A := eqn ▸ mem_sdiff.mpr ⟨he hx,hA⟩
          exact (mem_sdiff.mp (mem_sdiff.mp hm).1).2 hx⟩
      have paid := Nat.mul_le_mul_left k (show ((V\e)\A).card+1≤(V\A).card from lt)
      rw [Nat.mul_add_one] at paid
      have eqn := card_sdiff_add_card_eq_card he
      have keep := ih st av (V\e)
      have ec := size e (List.mem_cons_self ..)
      simp only [prune,ite_eq_left he]
      omega
    · simpa only [prune,ite_eq_right he] using ih st av V

/-- All positions of a single ordinary progression. -/
def terms (k a d : ℕ) := (range k).image (fun j=>a+j*d)

/-- The deterministic order uses position first and positive step second. -/
def edges (k N : ℕ) := (List.range N).flatMap (fun a=>
  (List.range N).map (fun h=>terms k a (h+1)))

def greedy (k N : ℕ) (V : Finset ℕ) := prune (edges k N) V

private theorem edge_data {k N : ℕ} {e : Finset ℕ} (he : e∈edges k N) :
    ∃ a<N, ∃ h<N, terms k a (h+1)=e := by
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp he
  obtain ⟨h,hh,eqn⟩ := List.mem_map.mp hm
  exact ⟨a,List.mem_range.mp ha,h,List.mem_range.mp hh,eqn⟩

theorem greedy_free {k N : ℕ} (hk : 2≤k) {V : Finset ℕ} (fit : V⊆range N) :
    APFree k (greedy k N V) := by
  intro a d hit
  by_contra! positive
  have inN {z} (hz : z∈greedy k N V) : z<N := mem_range.mp (fit (prune_subset _ V hz))
  have aN : a<N := inN (by simpa using hit 0 (by omega))
  have adN : a+d<N := inN (by simpa using hit 1 (by omega))
  have ed : terms k a d∈edges k N := List.mem_flatMap.mpr ⟨a,List.mem_range.mpr aN,
    List.mem_map.mpr ⟨d-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel (by omega)]⟩⟩
  have pos (e) (he : e∈edges k N) : e.Nonempty := by
    obtain ⟨s,_,h,_,rfl⟩ := edge_data he
    exact ⟨_,mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩
  apply prune_avoids pos V _ ed
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  exact hit j (mem_range.mp hj)

theorem greedy_budget {k N : ℕ} {A : Finset ℕ} (free : APFree k A) (V : Finset ℕ) :
    V.card≤(greedy k N V).card+k*(V\A).card := by
  apply prune_budget
  · intro e he
    obtain ⟨a,_,h,_,rfl⟩ := edge_data he
    exact (card_image_le).trans (card_range k).le
  · intro e he sub
    obtain ⟨a,_,h,_,rfl⟩ := edge_data he
    have impossible := free a (h+1) (fun j hj=>sub (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩))
    omega

/-- The largest greedy output is a genuine lower bound. On any covering
family its deficit is at most k−1 times the excess of the largest container. -/
theorem certificate {k N : ℕ} (hk : 2≤k) (F : Finset (Finset ℕ))
    (fit : ∀V∈F,V⊆range N)
    (cover : ∀ A⊆range N, APFree k A → ∃V∈F,A⊆V) :
    let lower := F.sup (fun V=>(greedy k N V).card)
    let upper := F.sup Finset.card
    lower≤r k N ∧ r k N≤upper ∧ k*r k N≤lower+(k-1)*upper := by
  dsimp only
  have low : F.sup (fun V=>(greedy k N V).card)≤r k N := Finset.sup_le (fun V hv=>
    le_r ((prune_subset _ V).trans (fit V hv)) (greedy_free hk (fit V hv)))
  obtain ⟨A,hA,af,sz⟩ := r_spec (by omega : 0<k) N
  obtain ⟨V,hv,AV⟩ := cover A hA af
  have high := le_sup (f:=Finset.card) hv
  have aV := card_le_card AV
  refine ⟨low,sz ▸ aV.trans high,?_⟩
  have b := greedy_budget (N:=N) af V
  have eqn := card_sdiff_add_card_eq_card AV
  have l := le_sup (f:=fun V=>(greedy k N V).card) hv
  have paid := Nat.mul_le_mul_left (k-1) high
  have split (z : ℕ) : k*z=(k-1)*z+z := by
    conv_lhs => rw [show k=(k-1)+1 by omega]
    ring
  rw [←sz]
  have identity : k*A.card+(k*((V\A).card))=k*V.card := by rw [←Nat.mul_add,add_comm A.card,eqn]
  rw [split V.card] at identity
  omega

end Erdos142SparseGreedy
