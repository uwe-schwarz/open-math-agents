import Erdos142Deformation
import Mathlib.Combinatorics.Pigeonhole

/-! A common finite phase improves the real margin needed to round two-site
fibers. Losing at most a 1/m fraction lets the real threshold decrease by 2/m. -/
noncomputable section
namespace Erdos142PhaseDeformation
open Finset Erdos142General Erdos142Deformation
open scoped Classical

/-- Some common phase rounds all but a 1/m fraction of the inputs with their
residuals in an interval of length strictly less than one. -/
theorem phase {A : Finset ℕ} {H m : ℕ} (hm : 2≤m) (h : ℕ→ℝ)
    (box : ∀x∈A, 0≤h x ∧ h x≤H) :
    ∃ B ⊆ A, ∃ q : ℕ→ℕ, ∃ θ : ℝ,
      (1-1/(m:ℝ))*A.card≤B.card ∧
      ∀ x ∈ B, q x≤H ∧ (q x:ℝ)≤h x+θ ∧ h x+θ<q x+1-1/(m:ℝ) := by
  classical
  have mp : 0<m := by omega
  have mr : (0:ℝ)<m := by exact_mod_cast mp
  let n (x : ℕ) := ⌊(m:ℝ)*h x⌋₊
  let digit (x : ℕ) := n x%m
  have total : A.card<(range m).card*(A.card/m+1) := by
    simpa using Nat.lt_mul_div_succ A.card mp
  obtain ⟨a,ha,minimal⟩ := exists_card_fiber_lt_of_card_lt_mul (f:=digit) total
  let E := A.filter (fun x => digit x=a)
  let B := A\E
  let t := m-1-a
  let q (x : ℕ) := n x/m + if a<digit x then 1 else 0
  have al := mem_range.mp ha
  have shift : a+t+1=m := by dsimp [t]; omega
  have maxshift : t<m := by omega
  change E.card<A.card/m+1 at minimal
  have cost : E.card*m≤A.card := (Nat.mul_le_mul_right _ (show E.card≤A.card/m by omega)).trans
    (Nat.div_mul_le_self _ _)
  have splitCard : B.card+E.card=A.card := card_sdiff_add_card_eq_card (filter_subset ..)
  refine ⟨B,sdiff_subset,q,(t:ℝ)/m,?_,?_⟩
  · have bound : (E.card:ℝ)*m≤A.card := by exact_mod_cast cost
    have split : (B.card:ℝ)+E.card=A.card := by exact_mod_cast splitCard
    field_simp [mr.ne']
    nlinarith only [split,bound,congrArg (fun u : ℝ => u*(m:ℝ)) split]
  · intro x hx
    obtain ⟨xa,xe⟩ := mem_sdiff.mp hx
    have distinct : digit x≠a := fun e => xe (mem_filter.mpr ⟨xa,e⟩)
    have cutoff : digit x<m := Nat.mod_lt _ mp
    have expansion : digit x + m*(n x/m) = n x := Nat.mod_add_div _ _
    have residue : m*q x≤n x+t ∧ n x+t+1≤m*q x+m-1 := by
      dsimp only [q]
      split_ifs <;> simp only [Nat.mul_add,Nat.mul_one,Nat.add_zero] <;> omega
    have nlow : (n x:ℝ)≤(m:ℝ)*h x := Nat.floor_le (mul_nonneg mr.le (box x xa).1)
    have nhigh : (m:ℝ)*h x<n x+1 := Nat.lt_floor_add_one _
    have rl : (m:ℝ)*q x≤n x+t := by exact_mod_cast residue.1
    have ru0 : n x+t+1+1≤m*q x+m := by have := residue.2; omega
    have ru : (n x:ℝ)+t+1+1≤(m:ℝ)*q x+m := by exact_mod_cast ru0
    have lo : (q x:ℝ)≤h x+(t:ℝ)/m := by
      field_simp [mr.ne']
      nlinarith only [rl,nlow]
    have hi : h x+(t:ℝ)/m<(q x:ℝ)+1-1/(m:ℝ) := by
      field_simp [mr.ne']
      nlinarith only [ru,nhigh]
    have tsmall : (t:ℝ)/m<1 := (div_lt_one mr).mpr (by exact_mod_cast maxshift)
    have lim : (q x:ℝ)<(H:ℝ)+1 := by linarith only [lo,tsmall,(box x xa).2]
    have hq : q x<H+1 := by exact_mod_cast lim
    exact ⟨by omega,lo,hi⟩

/-- A real signed separation of 4−2/m suffices for two-copy packing on
a fraction at least 1−1/m of the input sites. -/
theorem embed {A : Finset ℕ} {k N H m : ℕ} (hm : 2≤m) (hk : 3≤k)
    (fit : A⊆range N) (cap : APFree k A) (h : ℕ→ℝ) (box : ∀x∈A,0≤h x ∧ h x≤H)
    (sep : ∀x∈A,∀y∈A,∀z∈A,
      (x+z<2*y → 4-2/(m:ℝ)≤2*(2*(y:ℝ)-x-z)+2*h y-h x-h z) ∧
      (2*y<x+z → 4-2/(m:ℝ)≤2*((x:ℝ)+z-2*y)+h x+h z-2*h y)) :
    (2-2/(m:ℝ))*A.card≤r k (2*N+H) := by
  obtain ⟨B,sub,q,θ,size,info⟩ := phase hm h box
  let f (x : ℕ) := 2*x+q x
  have pack := embed_centers (T:=2*N+H) hk
    (show APFree k B from fun a d terms => cap a d (fun j hj => sub (terms j hj))) f
  have bound (x : ℕ) (hx : x∈B) : f x+1<2*N+H := by
    have := mem_range.mp (fit (sub hx))
    have := (info x hx).1
    dsimp [f]; omega
  have far {x y z : ℕ} (hx : x∈B) (hy : y∈B) (hz : z∈B)
      (e : f x+f z≤2*f y+2) (e' : 2*f y≤f x+f z+2) : x+z=2*y := by
    obtain ⟨xl,xu⟩ := (info x hx).2
    obtain ⟨yl,yu⟩ := (info y hy).2
    obtain ⟨zl,zu⟩ := (info z hz).2
    have le : (f x:ℝ)+f z≤2*f y+2 := by exact_mod_cast e
    have ge : 2*(f y:ℝ)≤f x+f z+2 := by exact_mod_cast e'
    dsimp only [f] at ge le
    push_cast at ge le
    obtain ⟨low,high⟩ := sep x (sub hx) y (sub hy) z (sub hz)
    simp only [div_eq_mul_inv] at low high yu xu zu
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · linarith only [low lt,yu,xl,zl,ge]
    · linarith only [high gt,xu,zu,yl,le]
  have nat := pack bound @far
  have mass : 2*(B.card:ℝ)≤r k (2*N+H) := by exact_mod_cast nat
  simp only [div_eq_mul_inv] at size ⊢
  linarith only [size,mass]

/-- Relaxing the rounding threshold strengthens the simultaneous inequalities
on the mean defect, signed drift, and maximum vertex load. -/
theorem witness {A : Finset ℕ} {k N H m : ℕ} (hm : 2≤m) (hk : 3≤k)
    (fit : A⊆range N) (cap : APFree k A) (ne : A.Nonempty) {K σ : ℝ}
    (kn : 0≤K) (sp : 0<σ) (bad : (r k (2*N+H):ℝ)+6*K/σ<(2-2/(m:ℝ))*A.card) :
    ∃ w : Triples A→ℝ, (∀t,0≤w t) ∧ ∑t,w t=1 ∧
      ∀g:A→ℝ, (∀x,g x∈Set.Icc 0 1) → ∀a:A,
        2*meanGap w + H*|drift w g| + K*load w a < 4+(σ-2/(m:ℝ)) := by
  apply witness_of_distribution
  apply bad_distribution_of_infeasible ne
  intro h u hb prob good
  obtain ⟨B,sub,lift,lost,box,margin⟩ := payoff_trim kn sp h u hb prob good
  have bcap : APFree k B := fun a d terms => cap a d (fun j hj => sub (terms j hj))
  have pack := embed hm hk (sub.trans fit) bcap lift box (fun x hx y hy z hz => by
    constructor
    · intro lt
      have constraint := margin x hx y hy z hz lt.ne
      have lr : (x:ℝ)+z<2*y := by exact_mod_cast lt
      rw [ite_eq_left lt,abs_of_neg (sub_neg.mpr lr)] at constraint
      linarith
    · intro gt
      have constraint := margin x hx y hy z hz gt.ne'
      have lr : 2*(y:ℝ)<x+z := by exact_mod_cast gt
      rw [ite_eq_right gt.not_gt,abs_of_pos (sub_pos.mpr lr)] at constraint
      linarith)
  have mr : (1:ℝ)≤m := by exact_mod_cast (by omega : 1≤m)
  have cf : 0≤2-2/(m:ℝ) := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have cm : 2-2/(m:ℝ)≤2 := sub_le_self _ (by positivity)
  have z := mul_le_mul_of_nonneg_left lost cf
  have err := mul_le_mul_of_nonneg_right cm (by positivity : 0≤3*K/σ)
  simp only [div_eq_mul_inv] at bad pack z err
  nlinarith only [bad,pack,z,err]

/-- A fixed doubling loss forces a probability assigning at least ε/10
mass to unit defects, uniformly over near-maximizers. Its signed drift
and vertex load obey the same simultaneous test. -/
theorem near_max {A : Finset ℕ} {k N j : ℕ} (hk : 3≤k) (fit : A⊆range N)
    (cap : APFree k A) (ne : A.Nonempty) {ε : ℝ} (ep : 0<ε) (e1 : ε≤1)
    (small : 2≤ε*(2:ℝ)^j) (large : (1-ε/4)*(r k N:ℝ)≤A.card)
    (loss : (r k (2*N):ℝ)≤2*(1-ε)*r k N) :
    ∃w : Triples A→ℝ, (∀t,0≤w t) ∧ ∑t,w t=1 ∧ ε/10<unitMass w ∧
      ∀g:A→ℝ, (∀x,g x∈Set.Icc 0 1) → ∀a:A,
        2*meanGap w + (N/3^j:ℕ)*|drift w g| +
          (ε^2*r k N/120)*load w a < 4-ε/5 := by
  let m := ⌈4/ε⌉₊
  have mr0 : 4/ε≤(m:ℝ) := Nat.le_ceil _
  have mr1 : (m:ℝ)<4/ε+1 := Nat.ceil_lt_add_one (by positivity)
  have mr : 4≤(m:ℝ)*ε := (div_le_iff₀ ep).mp mr0
  have mp : 2≤m := by
    by_contra! sm
    have ml : (m:ℝ)≤1 := by exact_mod_cast (by omega : m≤1)
    nlinarith only [mr,mul_le_mul_of_nonneg_right ml ep.le,e1]
  have mpos : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
  have mbound : (m:ℝ)*ε≤5 := by
    have z := mul_lt_mul_of_pos_right mr1 ep
    rw [add_mul,div_mul_cancel₀ _ ep.ne',one_mul] at z
    linarith
  let H := N/3^j
  let K := (1/(m:ℝ))*ε*r k N/24
  have kn : 0≤K := by dsimp only [K]; positivity
  have sinv : 0<(1/(m:ℝ)) := by positivity
  have rp : 0<(r k N:ℝ) := by exact_mod_cast ne.card_pos.trans_le (le_r fit cap)
  have pack : (2:ℝ)^j*r k H≤r k N := by exact_mod_cast Erdos142Summatory.small_scale (N:=N) hk j
  have top : (r k (2*N+H):ℝ)≤r k (2*N)+r k H := by exact_mod_cast r_add_le k (2*N) H (by omega)
  have fee : 6*K/(1/(m:ℝ)) = ε*(r k N)/4 := by dsimp only [K]; field_simp; ring
  have asize : (A.card:ℝ)≤r k N := by exact_mod_cast le_r fit cap
  have frac : 2/(m:ℝ)≤ε/2 := (div_le_iff₀ mpos).mpr (by linarith only [mr])
  have feeA := mul_le_mul frac asize (by positivity) (by positivity : 0≤ε/2)
  have bad : (r k (2*N+H):ℝ)+6*K/(1/(m:ℝ))<(2-2/(m:ℝ))*A.card := by
    rw [fee]
    nlinarith only [top,loss,large,mul_pos ep rp,feeA,
      mul_le_mul_of_nonneg_left pack ep.le,
      mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (r k H) : (0:ℝ)≤r k H)]
  obtain ⟨w,wp,ws,test⟩ := witness mp hk fit cap ne kn sinv bad
  have cutoff : ε/5≤1/(m:ℝ) := (le_div_iff₀ mpos).mpr (by linarith only [mbound])
  have charge : ε^2*r k N/120≤K := by
    dsimp only [K]
    nlinarith only [mul_le_mul_of_nonneg_right cutoff (mul_nonneg ep.le rp.le)]
  have loadpos (a : A) : 0≤load w a := by
    apply sum_nonneg
    intro t _
    apply mul_nonneg (wp t)
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  have bound (g : A→ℝ) (gg : ∀x,g x∈Set.Icc 0 1) (a : A) := test g gg a
  refine ⟨w,wp,ws,?_,?_⟩
  · obtain ⟨a,ha⟩ := ne
    have z := bound 0 (fun _ => ⟨le_rfl,zero_le_one⟩) ⟨a,ha⟩
    simp only [div_eq_mul_inv] at cutoff z
    nlinarith only [unit_min wp ws,cutoff,z,mul_nonneg kn (loadpos ⟨a,ha⟩),
      mul_nonneg (Nat.cast_nonneg H : (0:ℝ)≤H) (abs_nonneg (drift w 0))]
  · intro g gg a
    have z := bound g gg a
    have c := mul_le_mul_of_nonneg_right charge (loadpos a)
    simp only [div_eq_mul_inv] at cutoff z
    nlinarith only [cutoff,z,c]

end Erdos142PhaseDeformation
