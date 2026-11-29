import Erdos142GuardVolume

/-! Group active digits into fibers of possible witnesses. One digit far
from the taboo set suffices in each inactive fiber. -/
noncomputable section
namespace Erdos142RepeatedGuard
open Finset Erdos142GuardVolume
open scoped Classical

/-- If pinning constraints fix single mesh points at d sites, and each
of a family of bad events constrains w other sites to less than half of
their mesh, at least half of all the pinned mesh points remain. -/
private theorem count_clear {m Q w : ℕ} [NeZero Q] {ι : Type*} [Fintype ι]
    (S : Finset (Fin m)) (v : Fin m→ZMod Q) (bad : Fin m→Finset (ZMod Q))
    (sparse : ∀i,2*(bad i).card≤Q)
    (W : ι→Finset (Fin m)) (outside : ∀j,Disjoint S (W j))
    (wide : ∀j,w≤(W j).card) (enough : 2*Fintype.card ι≤2^w) :
    ∃V : Finset (Fin m→ZMod Q), Q^(m-S.card) ≤ 2*V.card ∧ ∀u∈V,
      (∀i∈S,u i=v i) ∧ ∀j,∃i∈W j,u i∉bad i := by
  let B (i : Fin m) := if i∈S then {v i} else univ
  let all := Fintype.piFinset B
  let D (j : ι) (i : Fin m) := if i∈W j then bad i else B i
  let events (j : ι) := Fintype.piFinset (D j)
  let lost := univ.biUnion events
  have full : all.card=Q^(m-S.card) := by
    dsimp only [all]
    rw [Fintype.card_piFinset]
    calc
      _ = ∏i:Fin m,if i∈Sᶜ then Q else 1 := by
        apply prod_congr rfl
        intro i _
        by_cases h:i∈S <;> simp [B,h]
      _ = _ := by rw [Fintype.prod_ite_mem]; simp [card_compl]
  have loss (j : ι) : 2^w*(events j).card ≤ all.card := by
    have point (i : Fin m) : (if i∈W j then 2 else 1)*(D j i).card≤(B i).card := by
      by_cases h:i∈W j
      · have ns : i∉S := fun hi=>disjoint_left.mp (outside j) hi h
        simpa [h,ns,D,B] using sparse i
      · simp [D,h]
    have powers : (∏i:Fin m,if i∈W j then 2 else 1 : ℕ)=2^(W j).card := by
      rw [Fintype.prod_ite_mem]; simp
    have bound := prod_le_prod (s:=univ) (fun i _=>point i)
    rw [prod_mul_distrib,powers] at bound
    simp only [events,all,Fintype.card_piFinset]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (wide j))).trans bound
  have crude : 2^w*lost.card≤(Fintype.card ι)*all.card := calc
    _ ≤ 2^w*(∑j:ι,(events j).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑_j:ι,all.card := by rw [mul_sum]; exact sum_le_sum (fun j _=>loss j)
    _ = _ := by simp
  have few : 2*lost.card≤all.card := by
    apply Nat.le_of_mul_le_mul_right (c:=2^w) _ (by positivity)
    nlinarith only [Nat.mul_le_mul_left 2 crude,Nat.mul_le_mul_right all.card enough]
  have basic := card_le_card_sdiff_add_card (s:=all) (t:=lost)
  refine ⟨all\lost,by omega,?_⟩
  intro u hu
  obtain ⟨hu,out⟩ := mem_sdiff.mp hu
  have p := Fintype.mem_piFinset.mp hu
  refine ⟨fun i hi=>by simpa [B,hi] using p i,?_⟩
  intro j
  by_contra! miss
  apply out
  apply mem_biUnion.mpr
  refine ⟨j,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
  intro i
  by_cases h:i∈W j <;> simp [D,h,miss,p i]

/-- At fixed Q the active-coordinate cost is exactly Q^d up to a factor 2;
successive coordinates in one witness fiber jointly handle the taboo set. -/
theorem guarded {p m Q w : ℕ} [NeZero p] [NeZero Q] {ι : Type*} [Fintype ι]
    (freq : Fin m→ZMod p)
    (net : ∀ θ : Fin m→ℂ, (∀i,‖θ i‖=1) → ∃x:ZMod p,∀i,‖ZMod.stdAddChar (freq i*x)-θ i‖≤1/(Q:ℝ))
    (S : Finset (Fin m)) (θ : Fin m→ℂ) (unit : ∀i,‖θ i‖=1)
    (taboo : Finset ℂ) (mesh : 82*taboo.card≤Q)
    (W : ι→Finset (Fin m)) (outside : ∀j,Disjoint S (W j))
    (wide : ∀j,w≤(W j).card) (enough : 2*Fintype.card ι≤2^w) :
    ∃G : Finset (ZMod p), p≤2*Q^S.card*G.card ∧ ∀x∈G,
      (∀i∈S,‖ZMod.stdAddChar (freq i*x)-θ i‖≤6/(Q:ℝ)) ∧
      ∀j, ∃i∈W j, ∀c∈taboo,18/(Q:ℝ)<‖ZMod.stdAddChar (freq i*x)-c‖ := by
  have qr : (0:ℝ)<Q := by exact_mod_cast NeZero.pos Q
  let z (i : Fin m) (x : ZMod p) := ZMod.stdAddChar (freq i*x)
  let near (i : Fin m) (x : ZMod p) (c : ℂ) := univ.filter
    (fun a:ZMod Q=>‖z i x*ZMod.stdAddChar a-c‖≤20/(Q:ℝ))
  let bad (x : ZMod p) (i : Fin m) := taboo.biUnion (near i x)
  have small (x : ZMod p) (i : Fin m) : 2*(bad x i).card≤Q := by
    have sz : (bad x i).card≤41*taboo.card := calc
      _ ≤ ∑c∈taboo,(near i x c).card := card_biUnion_le
      _ ≤ ∑_c∈taboo,41 := sum_le_sum (fun c _=>mesh_count Q 20 (z i x) c (AddChar.norm_apply ..))
      _ = _ := by simp [mul_comm]
    omega
  have pick (x:ZMod p) (i:Fin m) := mesh_hit Q (z i x) (θ i) (AddChar.norm_apply ..) (unit i)
  choose v hv using pick
  choose V count survive using (fun x=>count_clear S (v x) (bad x) (small x) W outside wide enough)
  let ok (x : ZMod p) := (∀i∈S,‖z i x-θ i‖≤6/(Q:ℝ)) ∧ ∀j,∃i∈W j,∀c∈taboo,18/(Q:ℝ)<‖z i x-c‖
  let G := univ.filter ok
  let X (u : Fin m→ZMod Q) := univ.filter (fun x=>u∈V x)
  have cx (u : Fin m→ZMod Q) : (X u).card≤G.card := by
    obtain ⟨t,ht⟩ := net (fun i=>ZMod.stdAddChar (u i)) (fun i=>AddChar.norm_apply ..)
    have prep (i : Fin m) (x : ZMod p) :
        ‖z i (x+t)-z i x*ZMod.stdAddChar (u i)‖≤1/(Q:ℝ) := by
      dsimp only [z]
      rw [mul_add,AddChar.map_add_eq_mul,←mul_sub,norm_mul,AddChar.norm_apply,one_mul]
      exact ht i
    have sub : (X u).image (·+t)⊆G := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨pins,win⟩ := survive x u (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
      · intro i hi
        have a := hv x i
        rw [←pins i hi] at a
        have tri := norm_sub_le_norm_sub_add_norm_sub (z i (x+t)) (z i x*ZMod.stdAddChar (u i)) (θ i)
        have rad : 1/(Q:ℝ)+Real.pi/Q≤6/Q := by rw [←add_div,div_le_div_iff_of_pos_right qr]; linarith [Real.pi_lt_four]
        exact tri.trans ((add_le_add (prep i x) a).trans rad)
      · intro j
        obtain ⟨i,im,off⟩ := win j
        refine ⟨i,im,fun c hc=>?_⟩
        have far : 20/(Q:ℝ)<‖z i x*ZMod.stdAddChar (u i)-c‖ := by
          by_contra! near
          exact off (mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨mem_univ _,near⟩⟩)
        have tri := norm_sub_le_norm_sub_add_norm_sub (z i x*ZMod.stdAddChar (u i)) (z i (x+t)) c
        have dprep : ‖z i x*ZMod.stdAddChar (u i)-z i (x+t)‖≤1/(Q:ℝ) := by
          simpa only [norm_sub_rev (z i (x+t))] using prep i x
        have fee : 1/(Q:ℝ)+18/Q≤20/Q := by rw [←add_div,div_le_div_iff_of_pos_right qr]; norm_num
        linarith only [tri,far,fee,dprep]
    simpa only [card_image_of_injective _ (add_left_injective t)] using card_le_card sub
  have sum : (∑x,(V x).card)=∑u,(X u).card := by
    simp only [X,card_filter]
    rw [sum_comm]
    simp
  have low : p*Q^(m-S.card)≤2*(∑x,(V x).card) := calc
    _ = ∑_x:ZMod p,Q^(m-S.card) := by simp
    _ ≤ ∑x,2*(V x).card := sum_le_sum fun x _=>count x
    _ = _ := by rw [mul_sum]
  have high : (∑u,(X u).card)≤Q^m*G.card := calc
    _ ≤ ∑_u : Fin m→ZMod Q,G.card := sum_le_sum fun u _=>cx u
    _ = _ := by simp
  have le : S.card ≤ m := by simpa using card_le_univ S
  have pw : Q^m=Q^S.card*Q^(m-S.card) := by rw [←pow_add,Nat.add_sub_of_le le]
  rw [pw] at high
  rw [sum] at low
  refine ⟨G,Nat.le_of_mul_le_mul_right (c:=Q^(m-S.card)) (by nlinarith only [low,Nat.mul_le_mul_left 2 high])
    (pow_pos (NeZero.pos Q) _),fun _ h=>(mem_filter.mp h).2⟩

end Erdos142RepeatedGuard
