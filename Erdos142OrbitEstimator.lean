import Erdos142OrbitWindows

/-! Evaluate the symmetric comparison using subsets of the h-th power
residues. Each input variable corresponds to a full orbit. -/
noncomputable section
namespace Erdos142OrbitEstimator
open Finset Filter Erdos142General Erdos142General.Folds Erdos142OrbitWindows
open scoped Classical Topology
variable {p : ℕ} [Fact p.Prime]

def classes (h : ℕ) : Finset (ZMod p) := univ.image (fun x : ZMod p => x^h)
def lift (h : ℕ) (B : Finset (ZMod p)) := univ.filter (fun x : ZMod p => x^h∈B)

theorem class_count {h : ℕ} (hp : 0<h) {g : ZMod p} (pg : IsPrimitiveRoot g h) :
    (classes (p:=p) h).card ≤ p/h+1 := by
  let Q := classes (p:=p) h
  let F (y : ZMod p) := (univ : Finset (ZMod p)).filter (fun x => x^h=y)
  have counts : p=∑y∈Q,(F y).card := by
    simpa only [card_univ,ZMod.card] using
      (card_eq_sum_card_fiberwise (s:=univ) (t:=Q) (f:=fun x => x^h)
        (fun x _ => mem_image_of_mem _ (mem_univ x)))
  have lower (y : ZMod p) (hy : y∈Q.erase 0) : h≤(F y).card := by
    obtain ⟨x,_,eq⟩ := mem_image.mp (mem_erase.mp hy).2
    have nz : x≠0 := fun e => (mem_erase.mp hy).1 (by rw [←eq,e,zero_pow hp.ne'])
    let f (i : ℕ) := g^i*x
    have sub : (range h).image f⊆F y := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _,by
        dsimp [f]; rw [mul_pow,←pow_mul,Nat.mul_comm,pow_mul,pg.pow_eq_one,one_pow,one_mul,eq]⟩
    have inj : Set.InjOn f (↑(range h)) := fun i hi j hj e =>
      pg.pow_inj (mem_range.mp hi) (mem_range.mp hj) (mul_right_cancel₀ nz e)
    simpa only [card_image_of_injOn inj,card_range] using card_le_card sub
  have l : (Q.erase 0).card*h≤p := by
    calc
      _ = ∑ _y∈Q.erase 0,h := by simp
      _ ≤ ∑ y∈Q.erase 0,(F y).card := sum_le_sum lower
      _ ≤ ∑y∈Q,(F y).card := sum_le_sum_of_subset_of_nonneg (erase_subset ..) (by intros; omega)
      _ = _ := counts.symm
  have z : (0:ZMod p)∈Q := mem_image.mpr ⟨0,mem_univ _,zero_pow hp.ne'⟩
  have := (Nat.le_div_iff_mul_le hp).mpr l
  have := card_erase_add_one z
  change Q.card≤_
  omega

theorem recover {h : ℕ} (hp : 0<h) {g : ZMod p} (pg : IsPrimitiveRoot g h)
    (A : Finset (ZMod p)) (invar : A.image (g*·)=A) :
    lift h (A.image (·^h))=A := by
  letI : NeZero h := ⟨hp.ne'⟩
  have stable (x : ZMod p) (hx : x∈A) (i : ℕ) : g^i*x∈A := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have e := mem_image_of_mem (g*·) ih
      simpa only [invar,pow_succ',mul_assoc] using e
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := mem_image.mp (mem_filter.mp hx).2
    by_cases z : y=0
    · have xx : x=0 := by
        by_contra t
        exact pow_ne_zero h t (by simpa [z,zero_pow hp.ne'] using eq.symm)
      simpa [xx,z] using hy
    have pow : (x/y)^h=1 := by rw [div_pow,eq,div_self (by rw [←eq]; exact pow_ne_zero _ z)]
    obtain ⟨i,_,e⟩ := pg.eq_pow_of_pow_eq_one pow
    have ex := (eq_div_iff z).mp e
    exact ex ▸ stable y hy i
  · exact fun hx => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ hx⟩

def maximum (k h : ℕ) : ℕ :=
  (((classes (p:=p) h).powerset).filter (fun B => Free k (lift h B))).sup (fun B => (lift h B).card)

theorem le_maximum {h k : ℕ} (hp : 0<h) {g : ZMod p} (pg : IsPrimitiveRoot g h)
    (A : Finset (ZMod p)) (free : Free k A) (st : A.image (g*·)=A) : A.card≤maximum (p:=p) k h := by
  let Q := A.image (·^h)
  have sub : Q⊆classes h := image_subset_image (subset_univ _)
  have eq := recover hp pg A st
  have ok : Q∈((classes h).powerset.filter (fun B => Free k (lift h B))) :=
    mem_filter.mpr ⟨mem_powerset.mpr sub,by simpa only [Q,eq] using free⟩
  have b := le_sup (f:=fun B => (lift h B).card) ok
  simpa only [maximum,Q,eq] using b

theorem maximum_le {k h : ℕ} (hk : 3≤k) : maximum (p:=p) k h≤r k p := by
  unfold maximum
  apply Finset.sup_le
  intro B hb
  let A := lift h B
  have free : Free k A := (mem_filter.mp hb).2
  have fr := free.fold_free (by omega : 2≤k) (by simp : Nat.Coprime 1 p) 0
  have fv : Folds.fold (q:=p) 1 0=ZMod.val := by funext x; simp [Folds.fold]
  rw [fv] at fr
  have sub : A.image ZMod.val⊆range p := by
    intro n hn
    obtain ⟨x,_,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (ZMod.val_lt x)
  simpa only [card_image_of_injective _ (ZMod.val_injective _)] using le_r sub fr

def fields (h N : ℕ) := (Ioc (2*N) (4*N)).filter (fun q => q.Prime ∧ h∣q-1 ∧
  (Erdos142UnityTags.obstruction h).natAbs<q ∧ 16*h^3≤q)
def fieldAt (N b : ℕ) := let Q := fields (order (stage N b)) N
  if ne:Q.Nonempty then Q.min' ne else 2
def evaluate (k N b : ℕ) := let q := fieldAt N b
  if pr : q.Prime then letI : Fact q.Prime := ⟨pr⟩; maximum (p:=q) k (order (stage N b)) else 0

/-- A field and an orbit order selected by finite arithmetic independent of
the input cap. Any diverging comparison budget is attained at every
sufficiently large interval length. -/
theorem all_lengths {k : ℕ} (hk : 3≤k) {b : ℕ→ℕ} (grow : Tendsto b atTop atTop) :
    ∀ᶠ N : ℕ in atTop, let h := order (stage N (b N))
      let q := fieldAt N (b N)
      h*r k N≤b N*evaluate k N (b N) ∧ evaluate k N (b N)≤4*r k N ∧
      ∃pr:q.Prime, letI : Fact q.Prime := ⟨pr⟩; (classes (p:=q) h).card≤4*N/h+1 := by
  filter_upwards [admit_fixed 0 grow] with N base
  let j := stage N (b N)
  let h := order j
  let q := fieldAt N (b N)
  have ok : Admit j N (b N) := Nat.findGreatest_spec (P:=fun u => Admit u N (b N)) (Nat.zero_le _) base
  obtain ⟨fee,z,hz,good⟩ := ok
  have ne : (fields h N).Nonempty := ⟨z,mem_filter.mpr ⟨hz,good⟩⟩
  have chosen : q∈fields h N := by simpa [q,fieldAt,j,h,ne] using min'_mem _ ne
  obtain ⟨rng,pr,dv,det,big⟩ := mem_filter.mp chosen
  letI : Fact q.Prime := ⟨pr⟩
  letI : NeZero (q-1) := ⟨by have := pr.two_le; omega⟩
  letI : HasEnoughRootsOfUnity (ZMod q) h := HasEnoughRootsOfUnity.of_dvd _ dv
  obtain ⟨g,pg⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (ZMod q) h
  have hp : 0<h := by dsimp [h,order]; positivity
  obtain ⟨A,free,stable,size⟩ := Erdos142OrbitCover.invariant hk hp (by positivity : 0<2^j) le_rfl g pg det big
  have eval : evaluate k N (b N)=maximum (p:=q) k h := dif_pos pr
  change h*r k N≤_ ∧ _ ∧ _
  rw [eval]
  refine ⟨?_,?_,⟨pr,(class_count hp pg).trans (Nat.add_le_add_right
    (Nat.div_le_div_right (mem_Ioc.mp rng).2) 1)⟩⟩
  · have r₁ : r k N≤r k (q/2) := r_mono k (by have := (mem_Ioc.mp rng).1; omega)
    exact (Nat.mul_le_mul_left h r₁).trans (size.trans (Nat.mul_le_mul fee (le_maximum hp pg A free stable)))
  · apply (maximum_le hk).trans ((r_mono k (mem_Ioc.mp rng).2).trans ?_)
    have four (n : ℕ) : r k (2*n)≤2*r k n := by simpa [two_mul] using r_add_le k n n (by omega)
    have a := four (2*N)
    rw [show 2*(2*N)=4*N by ring] at a
    have := four N
    omega

end Erdos142OrbitEstimator
