import Mathlib.Tactic

/-! A set of integers exceeding a fixed power-saving threshold contains
a translated Hilbert cube with distinct positive directions. -/
namespace Erdos142DenseHilbert
open Finset
open scoped Classical
noncomputable section

def overlap (S : Finset ℕ) (d : ℕ) := S.filter (fun x=>x+d∈S)

private theorem pairs (S : Finset ℕ) {N : ℕ} (fit : S⊆range N) :
    S.card^2≤2*∑ d∈range N,(overlap S d).card := by
  let P (d : ℕ) := (overlap S d).image (fun x=>(x,x+d)) ∪ (overlap S d).image (fun x=>(x+d,x))
  have sub : S×ˢ S⊆(range N).biUnion P := by
    rintro ⟨x,y⟩ h
    obtain ⟨xs,ys⟩ := mem_product.mp h
    have xn := mem_range.mp (fit xs)
    have yn := mem_range.mp (fit ys)
    rcases le_total x y with le|le
    · have e : x+(y-x)=y := by omega
      refine mem_biUnion.mpr ⟨y-x,mem_range.mpr (by omega),mem_union.mpr (Or.inl ?_)⟩
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨xs,by rw [e]; exact ys⟩,Prod.ext rfl e⟩
    · have e : y+(x-y)=x := by omega
      refine mem_biUnion.mpr ⟨x-y,mem_range.mpr (by omega),mem_union.mpr (Or.inr ?_)⟩
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨ys,by rw [e]; exact xs⟩,Prod.ext e rfl⟩
  have bound := (card_le_card sub).trans card_biUnion_le
  rw [card_product,←sq] at bound
  rw [mul_sum]
  apply bound.trans (sum_le_sum (fun d _=>?_))
  exact (card_union_le _ _).trans (by
    have a := card_image_le (s:=overlap S d) (f:=fun x=>(x,x+d))
    have b := card_image_le (s:=overlap S d) (f:=fun x=>(x+d,x))
    omega)

private theorem fresh (S F : Finset ℕ) {N h : ℕ} (fit : S⊆range N) (small : F.card≤h)
    (many : 4*(h+1)<S.card) :
    ∃d,0<d ∧ d∉F ∧ S.card^2≤4*N*(overlap S d).card := by
  let bad := insert 0 F
  let choices := range N\bad
  have sn := card_le_card fit
  rw [card_range] at sn
  have bc : bad.card≤h+1 := (card_insert_le ..).trans (Nat.add_le_add_right small 1)
  have ne : choices.Nonempty := by
    by_contra! empty
    have excluded : range N⊆bad := sdiff_eq_empty_iff_subset.mp empty
    have len := card_le_card excluded
    rw [card_range] at len
    omega
  obtain ⟨d,hd,best⟩ := choices.exists_max_image (fun d=>(overlap S d).card) ne
  have subset (j) : (overlap S j).card≤S.card := card_le_card (filter_subset _ _)
  have sums := sum_le_sum (s:=range N) (fun j hj=>
    show (overlap S j).card≤(if j∈bad then S.card else 0)+(overlap S d).card by
      by_cases e : j∈bad
      · simpa only [ite_eq_left e] using (subset j).trans (Nat.le_add_right ..)
      · rw [ite_eq_right e,zero_add]; exact best j (mem_sdiff.mpr ⟨hj,e⟩))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at sums
  have exc : (∑i∈range N,if i∈bad then S.card else 0)≤(h+1)*S.card := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    apply Nat.mul_le_mul_right
    exact (card_le_card (show (range N).filter (fun i=>i∈bad)⊆bad from fun x hx=>(mem_filter.mp hx).2)).trans bc
  have spend := Nat.mul_le_mul_right S.card many.le
  have count := pairs S fit
  have out := (mem_sdiff.mp hd).2
  refine ⟨d,by by_contra! zero; exact out (by simp [bad,Nat.eq_zero_of_le_zero zero]),
    fun e=>out (mem_insert_of_mem e),?_⟩
  nlinarith only [spend,count,sums,exc]

/-- At every fixed dimension, failure to contain such a cube gives a
power saving uniform over interval lengths and the forbidden directions. -/
theorem cube_or_sparse (t h : ℕ) :
    ∃C : ℕ,0<C ∧ ∀{N : ℕ} (S F : Finset ℕ), S⊆range N → F.card+t≤h →
      (∃a : ℕ,∃D : Finset ℕ,D.card=t ∧ 0∉D ∧ Disjoint D F ∧
        ∀U⊆D,a+∑i∈U,i∈S) ∨ S.card^(2^t)≤C*(N+1)^(2^t-1) := by
  induction t with
  | zero =>
    refine ⟨1,by omega,fun S F _ _=>?_⟩
    by_cases ne : S.Nonempty
    · obtain ⟨a,ha⟩ := ne
      left; refine ⟨a,∅,rfl,notMem_empty _,disjoint_empty_left _,?_⟩
      intro U hu; have eq := subset_empty.mp hu; simpa [eq] using ha
    · right; simp [not_nonempty_iff_eq_empty.mp ne]
  | succ t ih =>
    obtain ⟨C,cp,step⟩ := ih
    let e := 2^t
    let K := (4*(h+1))^(2*e)+4^e*C
    refine ⟨K,by dsimp [K]; positivity,?_⟩
    intro N S F fit small
    have ep : 0<e := by dsimp [e]; positivity
    have twice : 2^(t+1)=2*e := by rw [pow_succ]; dsimp only [e]; omega
    by_cases few : S.card≤4*(h+1)
    · right; rw [twice]
      apply (Nat.pow_le_pow_left few _).trans
      have le : (4*(h+1))^(2*e)≤K := Nat.le_add_right .. 
      exact le.trans (Nat.le_mul_of_pos_right _ (by positivity))
    · obtain ⟨d,dp,df,lower⟩ := fresh (h:=h) S F fit (by omega) (by omega)
      have fr : (insert d F).card+t≤h := by rw [card_insert_of_notMem df]; omega
      rcases step (overlap S d) (insert d F) ((filter_subset _ _).trans fit) fr with good|thin
      · obtain ⟨a,D,ds,nz,dis,all⟩ := good
        have freshD : d∉D := fun e=>disjoint_left.mp dis e (mem_insert_self ..)
        left; refine ⟨a,insert d D,by rw [card_insert_of_notMem freshD,ds],by simp [nz,dp.ne],?_,?_⟩
        · exact disjoint_left.mpr (fun x hx xf=>by
            rcases mem_insert.mp hx with rfl|xd
            · exact df xf
            · exact disjoint_left.mp dis xd (mem_insert_of_mem xf))
        · intro U hu
          by_cases use : d∈U
          · have sub : U.erase d⊆D := fun x hx=>(mem_insert.mp (hu (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
            have hit := (mem_filter.mp (all _ sub)).2
            have eq := sum_erase_add U (fun x=>x) use
            rw [←eq]; simpa only [Nat.add_assoc] using hit
          · exact (mem_filter.mp (all _ (fun x hx=>(mem_insert.mp (hu hx)).resolve_left (fun e=>use (e ▸ hx))))).1
      · right; rw [twice]
        have power := Nat.pow_le_pow_left lower e
        have grow := Nat.mul_le_mul_left (4^e*(N+1)^e) thin
        have nle : (4*N)^e≤4^e*(N+1)^e := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        have exp : e+(e-1)=2*e-1 := by omega
        calc
          S.card^(2*e) = (S.card^2)^e := pow_mul ..
          _ ≤ _ := power
          _ = (4*N)^e*(overlap S d).card^e := mul_pow .. 
          _ ≤ (4^e*(N+1)^e)*(overlap S d).card^e := Nat.mul_le_mul_right _ nle
          _ ≤ (4^e*(N+1)^e)*(C*(N+1)^(e-1)) := grow
          _ = (4^e*C)*(N+1)^(2*e-1) := by rw [←exp,pow_add]; ring
          _ ≤ K*(N+1)^(2*e-1) := Nat.mul_le_mul_right _ (Nat.le_add_left ..)

end
end Erdos142DenseHilbert
