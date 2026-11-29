import Erdos142GeneralPacking

/-! Sample an interval cap at one of several nearby integer dilations to
remove prescribed nonzero differences. -/
namespace Erdos142FixedDifferences
open Finset Erdos142General

/-- The set has none of the listed positive differences. -/
def Avoid (F A : Finset ℕ) : Prop := ∀ x∈A, ∀f∈F, x+f∉A

private lemma along {k H b a f : ℕ} {A : Finset ℕ} (hf : 0<f)
    (free : APFree k A) :
    ((range H).filter (fun i => a+f*(b+i)∈A)).card ≤ r k H := by
  refine le_r (filter_subset ..) ?_
  intro y d hit
  have eq := free (a+f*(b+y)) (f*d) (fun j hj => by
    have h := (mem_filter.mp (hit j hj)).2
    convert h using 1; ring)
  exact (Nat.mul_eq_zero.mp eq).resolve_left hf.ne'

theorem choose_step {k H b : ℕ} (hH : 0<H) (F A : Finset ℕ)
    (hF : ∀ f∈F, 0<f) (free : APFree k A) :
    ∃ i<H, H*(A.filter (fun a => ∃f∈F,a+f*(b+i)∈A)).card
      ≤ F.card*A.card*r k H := by
  classical
  let bad (i : ℕ) := A.filter (fun a => ∃f∈F,a+f*(b+i)∈A)
  have per (a) : ((range H).filter (fun i => ∃f∈F,a+f*(b+i)∈A)).card≤F.card*r k H := by
    let hits (f) := (range H).filter (fun i => a+f*(b+i)∈A)
    have sub : (range H).filter (fun i => ∃f∈F,a+f*(b+i)∈A) ⊆ F.biUnion hits := by
      intro i hi
      obtain ⟨f,hf,hit⟩ := (mem_filter.mp hi).2
      exact mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨(mem_filter.mp hi).1,hit⟩⟩
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ ∑ f∈F,(hits f).card := card_biUnion_le
      _ ≤ ∑ _f∈F,r k H := sum_le_sum (fun f hf => along (hF f hf) free)
      _ = _ := by simp
  have total : (∑ i∈range H,(bad i).card)≤F.card*A.card*r k H := calc
    _ = ∑a∈A,((range H).filter (fun i => ∃f∈F,a+f*(b+i)∈A)).card := by
      calc
        _ = ∑i∈range H, ∑a∈A, if (∃f∈F,a+f*(b+i)∈A) then 1 else 0 := by simp [bad]
        _ = _ := by rw [sum_comm]; simp
    _ ≤ ∑_a∈A,F.card*r k H := sum_le_sum (fun a _ => per a)
    _ = _ := by simp; ring
  obtain ⟨i,hi,lo⟩ := (range H).exists_min_image (fun i => (bad i).card)
    (nonempty_range_iff.mpr hH.ne')
  refine ⟨i,mem_range.mp hi,?_⟩
  calc
    _ = ∑_j∈range H,(bad i).card := by simp [bad]
    _ ≤ ∑j∈range H,(bad j).card := sum_le_sum lo
    _ ≤ _ := total

/-- For any interval cap of size s on [0,qN), a cap avoiding F on [0,N)
has size at least (s-r(HN)-|F|s*r(H)/H)/q, for every 1≤H≤q. -/
theorem sample {k N q H : ℕ} (hH : 0<H) (hq : H≤q)
    (F A : Finset ℕ) (hF : ∀ f∈F,0<f) (fit : A⊆range (q*N)) (free : APFree k A) :
    ∃ B⊆range N, APFree k B ∧ Avoid F B ∧
      H*A.card≤H*(q*B.card+r k (H*N))+F.card*A.card*r k H := by
  classical
  obtain ⟨i,hi,cheap⟩ := choose_step (b:=q-H+1) hH F A hF free
  let d := q-H+1+i
  have dpos : 0<d := by dsimp [d]; omega
  have dq : d≤q := by dsimp [d]; omega
  have span : q*N≤d*N+H*N := by
    rw [←Nat.add_mul]; exact Nat.mul_le_mul_right N (by dsimp [d]; omega)
  let bad := A.filter (fun a => ∃f∈F,a+f*d∈A)
  let tail := (range (H*N)).filter (fun y => d*N+y∈A)
  have tail_bound : tail.card≤r k (H*N) := le_r (filter_subset ..) (by
    intro a b h
    apply free (d*N+a) b
    exact fun j hj => by simpa only [Nat.add_assoc] using (mem_filter.mp (h j hj)).2)
  let part (c : ℕ) := (range N).filter (fun j => c+d*j∈A\bad)
  obtain ⟨c,_,maximal⟩ := (range d).exists_max_image (fun c => (part c).card)
    (nonempty_range_iff.mpr dpos.ne')
  let blocks := (range d).biUnion (fun a => (part a).image (fun j => a+d*j))
  have size : blocks.card≤d*(part c).card := calc
    _ ≤ ∑ a∈range d,((part a).image (fun j => a+d*j)).card := card_biUnion_le
    _ ≤ ∑ _a∈range d,(part c).card := sum_le_sum (fun a ha => card_image_le.trans (maximal a ha))
    _ = _ := by simp
  have cover : A⊆(bad∪tail.image (fun y => d*N+y))∪blocks := by
    intro x hx
    by_cases hb : x∈bad
    · exact mem_union_left _ (mem_union_left _ hb)
    by_cases hl : d*N≤x
    · apply mem_union_left
      apply mem_union_right
      have ex : d*N+(x-d*N)=x := by omega
      exact mem_image.mpr ⟨x-d*N,mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp (fit hx); omega),
        by simpa only [ex] using hx⟩,ex⟩
    · apply mem_union_right
      have e := Nat.mod_add_div x d
      have inside : x/d<N := (Nat.div_lt_iff_lt_mul dpos).mpr (by simpa only [Nat.mul_comm] using Nat.lt_of_not_ge hl)
      apply mem_biUnion.mpr
      exact ⟨x%d,mem_range.mpr (Nat.mod_lt _ dpos),mem_image.mpr ⟨x/d,
        mem_filter.mpr ⟨mem_range.mpr inside,by rw [e]; exact mem_sdiff.mpr ⟨hx,hb⟩⟩,e⟩⟩
  have total : A.card≤bad.card+r k (H*N)+q*(part c).card := calc
    _ ≤ _ := card_le_card cover
    _ ≤ (bad∪tail.image (fun y => d*N+y)).card+blocks.card := card_union_le .. 
    _ ≤ bad.card+(tail.image (fun y => d*N+y)).card+blocks.card := Nat.add_le_add_right (card_union_le ..) _
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left (card_image_le.trans tail_bound) _)
      (size.trans (Nat.mul_le_mul_right _ dq))
  refine ⟨part c,filter_subset ..,?_,?_,?_⟩
  · intro a b h
    have eq := free (c+d*a) (d*b) (fun j hj => by
      have v := (mem_sdiff.mp (mem_filter.mp (h j hj)).2).1
      convert v using 1; ring)
    exact (Nat.mul_eq_zero.mp eq).resolve_left dpos.ne'
  · intro x hx f hf hy
    have no := (mem_sdiff.mp (mem_filter.mp hx).2).2
    have ax := (mem_sdiff.mp (mem_filter.mp hx).2).1
    have ay := (mem_sdiff.mp (mem_filter.mp hy).2).1
    apply no
    exact mem_filter.mpr ⟨ax,f,hf,by convert ay using 1; ring⟩
  · change H*bad.card≤_ at cheap
    have bound := Nat.mul_le_mul_left H total
    nlinarith

/-- Extremal form of the forward-scale estimate. -/
theorem extremal {k N q H : ℕ} (hk : 0<k) (hH : 0<H) (hq : H≤q)
    (F : Finset ℕ) (hF : ∀f∈F,0<f) :
    ∃ B⊆range N, APFree k B ∧ Avoid F B ∧
      H*r k (q*N)≤H*(q*B.card+r k (H*N))+F.card*r k (q*N)*r k H := by
  obtain ⟨A,fit,free,size⟩ := r_spec hk (q*N)
  simpa only [size] using sample (N:=N) hH hq F A hF fit free

end Erdos142FixedDifferences
