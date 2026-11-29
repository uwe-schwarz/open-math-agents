import Erdos142GuardVolume
import Erdos142SensorEntropy

/-! Upper word-cell counts from a simultaneous net on a cyclic character
orbit. The mesh error enlarges the length of each bin additively. -/
noncomputable section
namespace Erdos142SensorCells
open Finset Real Erdos142SensorEntropy
open scoped Classical Fin.NatCast
variable {p d : ℕ} [NeZero p]

/-- An upper volume for arbitrary circular phase windows. The centers can
be translated separately and the mesh radius adds one to the arc radius. -/
theorem arc_volume {Q : ℕ} [NeZero Q] (freq : Fin d→ZMod p) (center : Fin d→ℂ)
    (D : ℕ) (net : ∀θ : Fin d→ℂ, (∀i,‖θ i‖=1) → ∃v : ZMod p,
      ∀i,‖ZMod.stdAddChar (freq i*v)-θ i‖≤1/(Q:ℝ)) (A : Finset (ZMod p))
    (guards : ∀ x∈A,∀i,‖ZMod.stdAddChar (freq i*x)-center i‖≤(D:ℝ)/Q) :
    A.card*Q^d ≤ p*(2*(D+1)+1)^d := by
  let z (i : Fin d) (x : ZMod p) := ZMod.stdAddChar (freq i*x)
  let window (i : Fin d) (x : ZMod p) := univ.filter (fun a : ZMod Q =>
    ‖z i x*ZMod.stdAddChar a-center i‖≤(D+1:ℕ)/ (Q:ℝ))
  let V (x : ZMod p) := Fintype.piFinset (fun i=>window i x)
  let N (u : Fin d→ZMod Q) := univ.filter (fun x=>u∈V x)
  have vc (x : ZMod p) : (V x).card≤(2*(D+1)+1)^d := by
    dsimp only [V]
    rw [Fintype.card_piFinset]
    simpa [window] using prod_le_prod (s:=univ) (fun i _=>Erdos142GuardVolume.mesh_count Q (D+1)
      (z i x) (center i) (AddChar.norm_apply ..))
  have lower (u : Fin d→ZMod Q) : A.card≤(N u).card := by
    obtain ⟨v,hv⟩ := net (fun i=>ZMod.stdAddChar (u i)) (fun _=>AddChar.norm_apply ..)
    have incl : A.image (·-v) ⊆ N u := by
      rintro _ hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      refine mem_filter.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr (fun i=>mem_filter.mpr ⟨mem_univ _,?_⟩)⟩
      have undo : z i (x-v)*z i v=z i x := by
        dsimp [z]
        rw [←AddChar.map_add_eq_mul]
        congr 1
        ring
      have err : ‖z i (x-v)*ZMod.stdAddChar (u i)-z i x‖≤1/(Q:ℝ) := by
        rw [←undo,←mul_sub,norm_mul,show ‖z i (x-v)‖=1 from AddChar.norm_apply ..,
          one_mul,norm_sub_rev]
        exact hv i
      have tri := norm_sub_le_norm_sub_add_norm_sub (z i (x-v)*ZMod.stdAddChar (u i))
        (z i x) (center i)
      have add := add_le_add err (guards x hx i)
      exact tri.trans (add.trans_eq (by push_cast;ring))
    simpa only [card_image_of_injective _ (show Function.Injective (fun x:ZMod p=>x-v)
      from fun _ _ h=>sub_left_inj.mp h)] using card_le_card incl
  calc
    _ = ∑_u : Fin d→ZMod Q,A.card := by simp [mul_comm]
    _ ≤ ∑u,(N u).card := sum_le_sum (fun u _=>lower u)
    _ = ∑x,(V x).card := by simp only [N,card_filter];rw [sum_comm];simp
    _ ≤ ∑_x : ZMod p,(2*(D+1)+1)^d := sum_le_sum (fun x _=>vc x)
    _ = _ := by simp

/-- Uniform simultaneous approximation in cyclic integer coordinates. -/
def Net (freq : Fin d→ZMod p) (e : ℕ) : Prop :=
  ∀ u : Fin d→ZMod p, ∃ v : ZMod p, ∀ i, ∃ j : ℤ, -(e:ℤ)≤j ∧ j≤e ∧
    freq i*v-u i=(j:ZMod p)

/-- A unit-circle net implies a cyclic integer net at the corresponding scale. -/
theorem of_phase (freq : Fin d→ZMod p) (e : ℕ)
    (net : ∀θ : Fin d→ℂ, (∀i,‖θ i‖=1) → ∃v:ZMod p,
      ∀i, ‖ZMod.stdAddChar (freq i*v)-θ i‖≤(4*e:ℝ)/p) : Net freq e := by
  intro u
  obtain ⟨v,hv⟩ := net (fun i=>ZMod.stdAddChar (u i)) (fun i=>AddChar.norm_apply ..)
  refine ⟨v,fun i=>?_⟩
  let z := freq i*v-u i
  refine ⟨z.valMinAbs,?_,?_,(ZMod.coe_valMinAbs _).symm⟩
  all_goals
    have chord := Erdos142GuardVolume.chord_lower z
    have eq : ‖ZMod.stdAddChar z-1‖=‖ZMod.stdAddChar (freq i*v)-ZMod.stdAddChar (u i)‖ := by
      rw [show ZMod.stdAddChar (freq i*v)-ZMod.stdAddChar (u i)=
        ZMod.stdAddChar (u i)*(ZMod.stdAddChar z-1) by
          rw [mul_sub,←AddChar.map_add_eq_mul,show u i+z=freq i*v by dsimp [z];abel,mul_one],
        norm_mul,AddChar.norm_apply,one_mul]
    rw [eq] at chord
    have pp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
    have small := (le_div_iff₀ pp).mp (hv i)
    have le : z.valMinAbs.natAbs≤e := by exact_mod_cast (show (z.valMinAbs.natAbs:ℝ)≤e by linarith)
    omega

/-- A bin of width `L`, permitting one partial bin at the cyclic endpoint. -/
def bin {L : ℕ} (_lp : 0<L) (x : ZMod p) : Fin (p/L+1) :=
  ⟨x.val/L,Nat.lt_succ_of_le (Nat.div_le_div_right x.val_lt.le)⟩

private def expanded (L e k : ℕ) : Finset (ZMod p) :=
  (Ico (-(e:ℤ)) (L+e:ℤ)).image (fun j:ℤ=>((k*L:ℕ):ZMod p)+(j:ZMod p))

omit [NeZero p] in
private theorem expanded_count (L e k : ℕ) : (expanded (p:=p) L e k).card≤L+2*e := by
  apply card_image_le.trans
  rw [Int.card_Ico]
  omega

/-- Every full bin vector occupies at most the product of its slightly
expanded side lengths, normalized by the ambient size. -/
theorem word_volume {e L : ℕ} (freq : Fin d→ZMod p) (net : Net freq e) (lp : 0<L)
    (w : Fin d→Fin (p/L+1)) :
    (univ.filter (fun x : ZMod p=>∀i,bin lp (freq i*x)=w i)).card*p^d ≤ p*(L+2*e)^d := by
  let C := univ.filter (fun x : ZMod p=>∀i,bin lp (freq i*x)=w i)
  let V (x : ZMod p) := Fintype.piFinset (fun i=>(expanded (p:=p) L e (w i).val).image (·-freq i*x))
  let N (u : Fin d→ZMod p) := univ.filter (fun x => u∈V x)
  have vc (x : ZMod p) : (V x).card≤(L+2*e)^d := by
    dsimp only [V]
    rw [Fintype.card_piFinset]
    simpa using prod_le_prod (s:=univ) (fun i _=> (card_image_le (f:=fun a:ZMod p=>a-freq i*x)).trans
      (expanded_count (p:=p) L e (w i).val))
  have lower (u : Fin d→ZMod p) : C.card≤(N u).card := by
    obtain ⟨v,hv⟩ := net u
    have incl : C.image (·-v) ⊆ N u := by
      rintro _ hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      refine mem_filter.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr (fun i=>?_)⟩
      obtain ⟨j,lo,hi,eq⟩ := hv i
      have hc := congrArg Fin.val ((mem_filter.mp hx).2 i)
      change (freq i*x).val/L=(w i).val at hc
      let r := (freq i*x).val%L
      have rr : r<L := Nat.mod_lt _ lp
      have split : (freq i*x).val=(w i).val*L+r := by
        have e := Nat.mod_add_div (freq i*x).val L
        rw [hc,mul_comm L] at e
        omega
      have cast := congrArg (fun n:ℕ=>(n:ZMod p)) split
      rw [ZMod.natCast_zmod_val] at cast
      refine mem_image.mpr ⟨freq i*x-(j:ZMod p),?_,?_⟩
      · refine mem_image.mpr ⟨(r:ℤ)-j,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
        push_cast at cast ⊢
        linear_combination -cast
      · linear_combination eq
    simpa only [card_image_of_injective _ (show Function.Injective (fun x:ZMod p=>x-v) from fun _ _ h=>sub_left_inj.mp h)] using card_le_card incl
  change C.card*p^d≤_
  calc
    _ = ∑_u : Fin d→ZMod p,C.card := by simp [mul_comm]
    _ ≤ ∑u,(N u).card := sum_le_sum (fun u _=>lower u)
    _ = ∑x,(V x).card := by simp only [N,card_filter]; rw [sum_comm]; simp
    _ ≤ ∑_x : ZMod p,(L+2*e)^d := sum_le_sum (fun x _=>vc x)
    _ = _ := by simp

private theorem bin_cast {L : ℕ} (lp : 0<L) (x : ZMod p) :
    bin lp x=Nat.cast (R:=Fin (p/L+1)) (x.val/L) := by
  apply Fin.ext
  exact (Nat.mod_eq_of_lt (bin lp x).isLt).symm

/-- A nonnegative displacement of at most one bin width moves forward by at
most two cyclic bin labels, including the short last bin. -/
theorem close_forward {L t : ℕ} (lp : 0<L) (below : L<p) (small : t≤L) (x : ZMod p) :
    ∃ k : Fin 3, bin lp (x+(t:ZMod p))=bin lp x+Nat.cast (R:=Fin (p/L+1)) k.val := by
  have tv := ZMod.val_natCast_of_lt (small.trans_lt below)
  let y := x+(t:ZMod p)
  have near : (x.val+t)/L≤x.val/L+1 := by
    rw [←Nat.add_div_right _ lp]
    exact Nat.div_le_div_right (by omega)
  by_cases room : x.val+t<p
  · have val : y.val=x.val+t := by
      dsimp [y]; rw [ZMod.val_add_of_lt (by rwa [tv]),tv]
    have lo : x.val/L≤y.val/L := Nat.div_le_div_right (by omega)
    have hi : y.val/L≤x.val/L+1 := by simpa [val] using near
    let k := y.val/L-x.val/L
    refine ⟨⟨k,by dsimp [k];omega⟩,?_⟩
    change bin lp y=bin lp x+Nat.cast (R:=Fin (p/L+1)) k
    rw [bin_cast,bin_cast,←Nat.cast_add]
    exact congrArg _ (show y.val/L=x.val/L+k by dsimp [k];omega)
  · have val : y.val=x.val+t-p := by
      dsimp [y]; rw [ZMod.val_add_of_le (by rw [tv];omega),tv]
    have yl : y.val<L := by have := x.val_lt; omega
    have yl0 := Nat.div_eq_of_lt yl
    have low : p/L≤x.val/L+1 := (Nat.div_le_div_right (by omega : p≤x.val+t)).trans near
    have up : x.val/L≤p/L := Nat.div_le_div_right x.val_lt.le
    let k := p/L+1-x.val/L
    refine ⟨⟨k,by dsimp [k];omega⟩,?_⟩
    change bin lp y=bin lp x+Nat.cast (R:=Fin (p/L+1)) k
    rw [bin_cast,bin_cast,yl0,←Nat.cast_add,show x.val/L+k=p/L+1 by dsimp [k];omega]
    simp

/-- Six permitted permutations cover every signed one-bin displacement. -/
def offset (b : ℕ) [NeZero b] (a : Bool × Fin 3) : Equiv.Perm (Fin b) :=
  Equiv.addRight (if a.1 then (Nat.cast (R:=Fin b) a.2.val) else -(Nat.cast (R:=Fin b) a.2.val))

theorem close_offset {L : ℕ} (lp : 0<L) (below : L<p) {x y : ZMod p} {j : ℤ}
    (lo : -(L:ℤ)≤j) (hi : j≤L) (eq : y-x=(j:ZMod p)) :
    ∃a : Bool × Fin 3, bin lp y=offset (p/L+1) a (bin lp x) := by
  by_cases pos : 0≤j
  · have bound : j.toNat≤L := by omega
    obtain ⟨k,hk⟩ := close_forward lp below bound x
    have e : x+(j.toNat:ZMod p)=y := by
      rw [←Int.cast_natCast,Int.toNat_of_nonneg pos]
      linear_combination -eq
    refine ⟨(true,k),?_⟩
    simpa only [offset,Bool.true_eq,ite_true,Equiv.coe_addRight,e] using hk
  · have neg : 0≤-j := by omega
    have bound : (-j).toNat≤L := by omega
    obtain ⟨k,hk⟩ := close_forward lp below bound y
    have e : y+((-j).toNat:ZMod p)=x := by
      rw [←Int.cast_natCast,Int.toNat_of_nonneg neg,Int.cast_neg]
      linear_combination eq
    rw [e] at hk
    refine ⟨(false,k),?_⟩
    change bin lp y = bin lp x + -(Nat.cast (R:=Fin (p/L+1)) k.val)
    rw [hk,add_neg_cancel_right]

omit [NeZero p] in
private theorem uniform_push {ι : Type*} [DecidableEq ι] (A : Finset (ZMod p)) (f : ZMod p → ι) (z : ι) :
    push (fun _:A=>1/(A.card:ℝ)) (fun x:A=>f x.val) z =
      ((A.filter (fun x=>f x=z)).card:ℝ)/A.card := by
  let C := (univ : Finset A).filter (fun x=>f x.val=z)
  have im : C.image Subtype.val=A.filter (fun x=>f x=z) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨y.property,(mem_filter.mp hy).2⟩
    · intro hx
      obtain ⟨xa,xz⟩ := mem_filter.mp hx
      exact mem_image.mpr ⟨⟨x,xa⟩,mem_filter.mpr ⟨mem_univ _,xz⟩,rfl⟩
  have card := congrArg Finset.card im
  rw [card_image_of_injective _ Subtype.val_injective] at card
  simp only [push,←sum_filter,sum_const,nsmul_eq_mul]
  change (C.card:ℝ)*(1/(A.card:ℝ))=_
  rw [card]
  ring

/-- For any cyclic set whose differences are certified by a short interval
on one of the given sensors, a fine cyclic net discharges joint word
domination. All frequencies have the same image of the set, as in an orbit
of multiplicative symmetries. -/
theorem cyclic_cost {h e L : ℕ} (A S : Finset (ZMod p)) (ne : A.Nonempty)
    (freq : Fin h→ZMod p) (inj : ∀i,Function.Injective (freq i*·))
    (same : ∀i,A.image (freq i*·)=S) (lp : 0<L) (below : L<p) (dp : 0<d)
    (cover : ∀x∈A,∀y∈A,∃i,∃j:ℤ, -(L:ℤ)≤j ∧ j≤L ∧ freq i*(y-x)=(j:ZMod p))
    (pick : Fin d→Fin h) (net : Net (fun i=>freq (pick i)) e)
    {n : ℝ} (hn : 1≤n) (size : (h:ℝ)*6≤n^4) (bins : 4*exp 2*n^4≤(p/L+1:ℕ)) :
    (d:ℝ)*log n/(4*n^2) ≤ log ((p:ℝ)/A.card*
      (((p/L+1:ℕ):ℝ)*((L:ℝ)+2*e)/p)^d) := by
  let b := p/L+1
  let μ (_ : A) := 1/(A.card:ℝ)
  let coord (i : Fin h) (x : A) := bin lp (freq i*x.val)
  let m (j : Fin b) : ℝ := ((S.filter (fun x=>bin lp x=j)).card:ℝ)/A.card
  have ac : (0:ℝ)<A.card := by exact_mod_cast ne.card_pos
  have pc : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have bc : (0:ℝ)<b := by exact_mod_cast Nat.succ_pos _
  have lr : (0:ℝ)<L := by exact_mod_cast lp
  have total : ∑x:A,μ x=1 := by simp [μ,ac.ne']
  have rows (i : Fin h) : push μ (coord i)=m := by
    ext j
    rw [show push μ (coord i) j=((A.filter (fun x=>bin lp (freq i*x)=j)).card:ℝ)/A.card from
      uniform_push A (fun x=>bin lp (freq i*x)) j]
    dsimp only [m]
    rw [←same i,filter_image,card_image_of_injective _ (inj _)]
  have near (x y : A) : ∃i,∃a,coord i y=offset b a (coord i x) := by
    obtain ⟨i,j,lo,hi,eq⟩ := cover x x.property y y.property
    rw [mul_sub] at eq
    exact ⟨i,close_offset lp below lo hi eq⟩
  let M := (p:ℝ)/A.card*((b:ℝ)*((L:ℝ)+2*e)/p)^d
  have mp : 0<M := by dsimp [M]; positivity
  apply guarded_difference_cost dp μ (by intro;dsimp [μ];positivity) total coord m rows (offset b) near pick
    (D:=log M) _ hn (by simpa using size) bins
  intro w
  let label (x : ZMod p) (i : Fin d) := bin lp (freq (pick i)*x)
  rw [show push μ (fun x i=>coord (pick i) x) w=((A.filter (fun x=>label x=w)).card:ℝ)/A.card from
    uniform_push A label w,exp_log mp]
  have sub : (A.filter (fun x=>label x=w)) ⊆ univ.filter (fun x:ZMod p=>∀i,label x i=w i) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,congrFun (mem_filter.mp hx).2⟩
  have count := (Nat.mul_le_mul_right (p^d) (card_le_card sub)).trans (word_volume _ net lp w)
  have realCount : ((A.filter (fun x=>label x=w)).card:ℝ)*(p:ℝ)^d ≤ (p:ℝ)*((L:ℝ)+2*e)^d := by
    exact_mod_cast count
  dsimp only [M]
  rw [div_pow,mul_pow]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right realCount (pow_pos bc d).le]

/-- Sufficient net precision makes the entire discretization expense at
most one unit of logarithmic density. -/
theorem cyclic_cost_clean {h e L : ℕ} (A S : Finset (ZMod p)) (ne : A.Nonempty)
    (freq : Fin h→ZMod p) (inj : ∀i,Function.Injective (freq i*·))
    (same : ∀i,A.image (freq i*·)=S) (lp : 0<L) (below : L<p) (dp : 0<d)
    (cover : ∀x∈A,∀y∈A,∃i,∃j:ℤ, -(L:ℤ)≤j ∧ j≤L ∧ freq i*(y-x)=(j:ZMod p))
    (pick : Fin d→Fin h) (net : Net (fun i=>freq (pick i)) e)
    {n : ℝ} (hn : 1≤n) (size : (h:ℝ)*6≤n^4) (bins : 4*exp 2*n^4≤(p/L+1:ℕ))
    (precision : d*((p/L+1)*(L+2*e)) ≤ (d+1)*p) :
    (d:ℝ)*log n/(4*n^2) ≤ log ((p:ℝ)/A.card)+1 := by
  apply (cyclic_cost A S ne freq inj same lp below dp cover pick net hn size bins).trans
  let t := ((p/L+1:ℕ):ℝ)*((L:ℝ)+2*e)/p
  have pc : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have ac : (0:ℝ)<A.card := by exact_mod_cast ne.card_pos
  have lr : (0:ℝ)<L := by exact_mod_cast lp
  have br : (0:ℝ)<(p/L+1:ℕ) := by exact_mod_cast Nat.succ_pos _
  have tp : 0<t := by dsimp [t]; positivity
  have pr : (d:ℝ)*(((p/L+1:ℕ):ℝ)*((L:ℝ)+2*e)) ≤ (d+1:ℝ)*p := by
    exact_mod_cast precision
  have dt : (d:ℝ)*t≤d+1 := by
    dsimp [t]
    rw [←mul_div_assoc,div_le_iff₀ pc]
    exact pr
  change log ((p:ℝ)/A.card*t^d)≤_
  rw [Real.log_mul (div_pos pc ac).ne' (pow_pos tp d).ne',Real.log_pow]
  nlinarith only [dt,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos tp) (Nat.cast_nonneg d)]

end Erdos142SensorCells
