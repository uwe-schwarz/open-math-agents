import Erdos142DifferenceProfile
import Erdos142DifferenceCriterion

/-! # Packing two distinct caps when their joint sumset is small -/

namespace Erdos142CrossSumGrowth
open Finset Erdos142General Erdos142Erasure
open scoped Pointwise Classical

private theorem twice_free {k : ℕ} (hk : 3≤k) {A : Finset ℕ} (af : APFree k A) :
    APFree k (A.image (2*·)) := by
  apply Erdos142SumsetModel.free_image hk af
  intro x hx y hy z hz e
  omega

private lemma shifted_injective (A : Finset ℕ) (s : ℕ) : (shift A s).card=A.card :=
  card_image_of_injective _ (fun _ _ => Nat.add_right_cancel)

private theorem pack {k N M t : ℕ} (hk : 3≤k) {P Q : Finset ℕ}
    (fitA : P⊆range N) (fitB : Q⊆range M) (pc : APFree k P) (qc : APFree k Q)
    (left : ∀x∈P,∀b∈Q,∀y∈P,x+b+N+t≠2*y)
    (right : ∀x∈P,∀b∈Q,∀v∈Q,2*v+N+t≠x+b) :
    P.card+Q.card≤r k (N+M+t) := by
  let S := shift Q (N+t)
  have low {x} (hx : x∈P) : x<N := mem_range.mp (fitA hx)
  have placed {z} (hz : z∈S) : ∃b∈Q, z=b+N+t := by
    obtain ⟨b,bb,eq⟩ := mem_image.mp hz
    exact ⟨b,bb,by omega⟩
  have qfit {z} (hz : z∈S) : z∈Ico N (N+M+t) := by
    obtain ⟨b,bq,rfl⟩ := placed hz
    have := mem_range.mp (fitB bq)
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have mixed : ∀ x∈P, ∀z∈S, ∀ y∈P∪S, x+z=2*y → False := by
    intro x xp z zs y ys eq
    obtain ⟨b,bq,rfl⟩ := placed zs
    rcases mem_union.mp ys with yp|ys
    · exact (left x xp b bq y yp) (by omega)
    · obtain ⟨v,vq,rfl⟩ := placed ys
      exact (right x xp b bq v vq) (by omega)
  have free := Erdos142DifferenceProfile.signed_window hk pc (shift_free (by omega) qc (N+t))
    (fun _ h=>qfit h) (fun _ h=>Or.inl (low h)) (Or.inr (Or.inl (fun _ h=>low h))) mixed
  have fit : P∪S⊆range (N+M+t) := by
    intro x hx
    refine mem_range.mpr ?_
    rcases mem_union.mp hx with p|q
    · have := low p;omega
    · exact (mem_Ico.mp (qfit q)).2
  have bd := le_r fit free
  have dis : Disjoint P S := disjoint_left.mpr (fun _ p q=>(low p).not_ge (mem_Ico.mp (qfit q)).1)
  rw [card_union_of_disjoint dis] at bd
  have ss : S.card=Q.card := shifted_injective .. 
  omega

/-- Two possibly unrelated cap sets, including different widths. -/
theorem cross_sum {k N M : ℕ} (hk : 3≤k) {A B : Finset ℕ}
    (fitA : A⊆range N) (fitB : B⊆range M) (af : APFree k A) (bf : APFree k B) :
    A.card+B.card ≤ r k (N+M) + 3*r k (A+B).card := by
  classical
  let C := A+B
  let H := C.card
  by_cases ca : A.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ca,card_empty,zero_add]
    exact (le_r fitB bf).trans ((r_mono k (by omega : M≤N+M)).trans (Nat.le_add_right ..))
  by_cases cb : B.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp cb,card_empty,add_zero]
    exact (le_r fitA af).trans ((r_mono k (by omega : N≤N+M)).trans (Nat.le_add_right ..))
  obtain ⟨a,ha⟩ := ca
  obtain ⟨b,hb⟩ := cb
  have hp : 0<H := card_pos.mpr ⟨a+b,add_mem_add ha hb⟩
  let D := A.image (2*·)
  let E := shift (B.image (2*·)) N
  let Z := shift C (N+(H-1))
  let L (t : ℕ) := A.filter (fun x => 2*x+(H-1-t)∈Z)
  let R (t : ℕ) := B.filter (fun x => 2*x+N+t∈C)
  have lcost (t : ℕ) : (L t).card≤((shift D (H-1-t))∩Z).card := by
    apply card_le_card_of_injOn (fun x=>2*x+(H-1-t))
    · intro x hx
      obtain ⟨xa,zz⟩ := mem_filter.mp hx
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_image_of_mem _ xa),zz⟩
    · intro x hx y hy eq
      dsimp at eq
      omega
  have rcost (t : ℕ) : (R t).card≤((shift E t)∩C).card := by
    apply card_le_card_of_injOn (fun x=>2*x+N+t)
    · intro x hx
      obtain ⟨xb,cc⟩ := mem_filter.mp hx
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ xb)),cc⟩
    · intro x hx y hy eq
      dsimp at eq
      omega
  have lsum : (∑t∈range H,(L t).card) ≤ H*r k H := by
    calc
      _ ≤ ∑t∈range H,((shift D (H-1-t))∩Z).card := sum_le_sum (fun i _=>lcost i)
      _ = ∑t∈range H,((shift D t)∩Z).card := by
        apply sum_bij' (fun i _ => H-1-i) (fun i _ => H-1-i)
          <;> intros <;> simp_all only [mem_range] <;> omega
      _ ≤ _ := by
        simpa only [Z,shifted_injective] using
          (incidences (h:=H) (by omega : 0<k) (twice_free hk af) Z)
  have rsum : (∑t∈range H,(R t).card) ≤ H*r k H :=
    (sum_le_sum (fun i _=>rcost i)).trans (incidences (h:=H) (by omega : 0<k)
      (shift_free (by omega) (twice_free hk bf) N) C)
  obtain ⟨t,tm,minimal⟩ := (range H).exists_min_image (fun t=>(L t).card+(R t).card)
    (nonempty_range_iff.mpr hp.ne')
  have ts := mem_range.mp tm
  have loss : (L t).card+(R t).card≤2*r k H := by
    have sum := sum_le_sum minimal
    rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at sum
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [lsum,rsum,sum]
  let P := A\L t
  let Q := B\R t
  have bd := pack (N:=N) (M:=M) (t:=t) hk
    (sdiff_subset.trans fitA : P⊆range N) (sdiff_subset.trans fitB : Q⊆range M)
    (fun x d terms=>af x d (fun j hj=>(mem_sdiff.mp (terms j hj)).1))
    (fun x d terms=>bf x d (fun j hj=>(mem_sdiff.mp (terms j hj)).1))
    (by
      intro x xp b bq y yp eq
      have cs : x+b∈C := add_mem_add (mem_sdiff.mp xp).1 (mem_sdiff.mp bq).1
      exact (mem_sdiff.mp yp).2 (mem_filter.mpr
        ⟨(mem_sdiff.mp yp).1,mem_image.mpr ⟨x+b,cs,by omega⟩⟩))
    (by
      intro x xp b bq v vq eq
      have cs : x+b∈C := add_mem_add (mem_sdiff.mp xp).1 (mem_sdiff.mp bq).1
      exact (mem_sdiff.mp vq).2 (mem_filter.mpr ⟨(mem_sdiff.mp vq).1,eq ▸ cs⟩))
  have bound := bd.trans (r_mono k (by omega : N+M+t≤N+M+H))
  have pa : P.card+(L t).card=A.card := card_sdiff_add_card_eq_card (filter_subset ..)
  have qb : Q.card+(R t).card=B.card := card_sdiff_add_card_eq_card (filter_subset ..)
  change P.card+Q.card≤r k (N+M+H) at bound
  have split := r_add_le k (N+M) H (by omega)
  change A.card+B.card≤r k (N+M)+3*r k H
  omega

/-- Restrict the sumset to either prescribed parity. The two inputs may be chosen independently. -/
theorem cross_sum_parity {k N M e : ℕ} (hk : 3≤k) (he : e≤1) {A B : Finset ℕ}
    (fitA : A⊆range N) (fitB : B⊆range M) (af : APFree k A) (bf : APFree k B) :
    A.card+B.card ≤ r k (N+M) + 4*r k (((A+B).filter (fun s=>s%2=e)).card+1) := by
  classical
  let C := (A+B).filter (fun s=>s%2=e)
  let H := C.card+1
  let b := (N+e)%2
  have bnd : b≤1 := by dsimp [b]; omega
  have parity : (N+b)%2=e := by dsimp [b]; omega
  let Z := C.image (fun s=>(s+N+b)/2+(H-1))
  let W := C.image (fun s=>(s-(N+b))/2)
  let L (j : ℕ) := A.filter (fun x=>x+(H-1-j)∈Z)
  let R (j : ℕ) := B.filter (fun x=>x+j∈W)
  have cost (A' : Finset ℕ) (fr : APFree k A') (F : Finset ℕ) (sz : F.card≤H) :
      (∑j∈range H, (A'.filter (fun x=>x+j∈F)).card) ≤ H*r k H := by
    calc
      _ ≤ ∑j∈range H, ((shift A' j) ∩ F).card := by
        apply sum_le_sum
        intro j _
        apply card_le_card_of_injOn (fun x=>x+j)
        · intro x h
          exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
        · intro x _ y _ h
          exact Nat.add_right_cancel h
      _ ≤ _ := (incidences (h:=H) (by omega : 0<k) fr F).trans (Nat.mul_le_mul_right _ sz)
  have hp : 0<H := Nat.succ_pos _
  have lsum : (∑j∈range H,(L j).card) ≤ H*r k H := by
    calc
      _ = ∑j∈range H,(A.filter (fun x=>x+j∈Z)).card := by
        apply sum_bij' (fun j _=>H-1-j) (fun j _=>H-1-j)
          <;> intros <;> simp_all only [mem_range] <;> first | rfl | omega
      _ ≤ _ := cost A af Z ((card_image_le (s:=C)).trans (by dsimp [H];omega))
  have rsum := cost B bf W ((card_image_le (s:=C)).trans (by dsimp [H];omega))
  change (∑j∈range H,(R j).card) ≤ H*r k H at rsum
  obtain ⟨t,tm,low⟩ := (range H).exists_min_image (fun j=>(L j).card+(R j).card)
    (nonempty_range_iff.mpr hp.ne')
  have ht := mem_range.mp tm
  have loss : (L t).card+(R t).card≤2*r k H := by
    have sum := sum_le_sum low
    rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at sum
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [lsum,rsum,sum]
  let P := A\L t
  let Q := B\R t
  have bound := pack (N:=N) (M:=M) (t:=b+2*t) hk
    (sdiff_subset.trans fitA : P⊆range N) (sdiff_subset.trans fitB : Q⊆range M)
    (fun x d terms=>af x d (fun j hj=>(mem_sdiff.mp (terms j hj)).1))
    (fun x d terms=>bf x d (fun j hj=>(mem_sdiff.mp (terms j hj)).1))
    (by
      intro x xp z zq y yp eq
      have cs : x+z∈C := mem_filter.mpr
        ⟨add_mem_add (mem_sdiff.mp xp).1 (mem_sdiff.mp zq).1,by omega⟩
      exact (mem_sdiff.mp yp).2 (mem_filter.mpr
        ⟨(mem_sdiff.mp yp).1,mem_image.mpr ⟨x+z,cs,by omega⟩⟩))
    (by
      intro x xp z zq y yq eq
      have cs : x+z∈C := mem_filter.mpr
        ⟨add_mem_add (mem_sdiff.mp xp).1 (mem_sdiff.mp zq).1,by omega⟩
      exact (mem_sdiff.mp yq).2 (mem_filter.mpr
        ⟨(mem_sdiff.mp yq).1,mem_image.mpr ⟨x+z,cs,by omega⟩⟩))
  have total := bound.trans (r_mono k (by omega : N+M+(b+2*t)≤N+M+(H+H)))
  change P.card+Q.card≤r k (N+M+(H+H)) at total
  have cut := r_add_le k (N+M) (H+H) (by omega)
  have twice := r_add_le k H H (by omega)
  have pa : P.card+(L t).card=A.card := card_sdiff_add_card_eq_card (filter_subset ..)
  have qb : Q.card+(R t).card=B.card := card_sdiff_add_card_eq_card (filter_subset ..)
  change A.card+B.card≤r k (N+M)+4*r k H
  omega

/-- Quantitative joint support at any specified parity when two input caps
cannot both fit at the sum of their widths. -/
theorem parity_scale {k N M e j : ℕ} (hk : 3≤k) (he : e≤1) {A B : Finset ℕ}
    (fitA : A⊆range N) (fitB : B⊆range M) (af : APFree k A) (bf : APFree k B)
    (excess : 4*r k M < 2^j*(A.card+B.card-r k (N+M))) :
    M < 3^j*(((A+B).filter (fun s=>s%2=e)).card+1) := by
  let H := ((A+B).filter (fun s=>s%2=e)).card+1
  have grow (i : ℕ) : 2^i*r k H ≤ r k (3^i*H) := by
    induction i with
    | zero => simp
    | succ i ih => simpa only [pow_succ',Nat.mul_assoc] using
        (Nat.mul_le_mul_left 2 ih).trans (r_ternary k hk (3^i*H))
  by_contra! small
  have limit := (grow j).trans (r_mono k small)
  have base := cross_sum_parity hk he fitA fitB af bf
  change A.card+B.card≤r k (N+M)+4*r k H at base
  have deficit : A.card+B.card-r k (N+M) ≤ 4*r k H := by omega
  have cmp := Nat.mul_le_mul_left (2^j) deficit
  nlinarith only [cmp,excess,limit]

/-- The signed cross-differences of either prescribed parity. -/
def differenceParity (A B : Finset ℕ) (e : ℕ) : Finset ℤ :=
  ((A×ˢB).image (fun p=>(p.1:ℤ)-p.2)).filter (fun v=>v%2=(e:ℤ))

theorem cross_difference_parity {k N M e : ℕ} (hk : 3≤k) (he : e≤1) {A B : Finset ℕ}
    (fitA : A⊆range N) (fitB : B⊆range M) (af : APFree k A) (bf : APFree k B) :
    A.card+B.card ≤ r k (N+M)+4*r k ((differenceParity A B e).card+1) := by
  let U := M-1
  let B' := B.image (fun b=>U-b)
  have lt {b} (hb : b∈B) := mem_range.mp (fitB hb)
  have fit : B'⊆range M := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    have := lt hb
    dsimp [U]
    exact mem_range.mpr (by omega)
  have fr : APFree k B' := by
    apply Erdos142SumsetModel.free_image hk bf
    intro x hx y hy z hz eq
    have := lt hx; have := lt hy; have := lt hz
    dsimp [U] at eq
    omega
  have bc : B'.card=B.card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    have := lt hx; have := lt hy
    dsimp [U] at eq
    omega
  let p := (e+U)%2
  have cp := cross_sum_parity hk (show p≤1 by dsimp [p];omega) fitA fit af fr
  let D := ((A+B').filter (fun s=>s%2=p))
  have sc : D.card ≤ (differenceParity A B e).card := by
    apply card_le_card_of_injOn (fun x : ℕ =>(x:ℤ)-(U:ℤ))
    · intro x hx
      obtain ⟨mem,par⟩ := mem_filter.mp hx
      obtain ⟨a,aa,y,yy,rfl⟩ := mem_add.mp mem
      obtain ⟨b,bb,rfl⟩ := mem_image.mp yy
      have ub : b≤U := by have := lt bb; dsimp [U]; omega
      dsimp [p] at par
      apply mem_filter.mpr
      constructor
      · exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨aa,bb⟩,by dsimp;omega⟩
      · dsimp
        omega
    · intro x _ y _ eq
      dsimp at eq
      omega
  rw [bc] at cp
  exact cp.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (r_mono k (Nat.succ_le_succ sc))) _)

/-- The smaller of the joint sum and signed difference supports at one parity. -/
def support (A B : Finset ℕ) (e : ℕ) :=
  min ((A+B).filter (fun s=>s%2=e)).card (differenceParity A B e).card

theorem two_signs {k N M e : ℕ} (hk : 3≤k) (he : e≤1) {A B : Finset ℕ}
    (fitA : A⊆range N) (fitB : B⊆range M) (af : APFree k A) (bf : APFree k B) :
    A.card+B.card≤r k (N+M)+4*r k (support A B e+1) := by
  unfold support
  rcases le_total ((A+B).filter (fun s=>s%2=e)).card (differenceParity A B e).card with h|h
  · rw [min_eq_left h]
    exact cross_sum_parity hk he fitA fitB af bf
  · rw [min_eq_right h]
    exact cross_difference_parity hk he fitA fitB af bf

open Filter Erdos142General.Periodic
open scoped Asymptotics Topology

/-- Independent near-maximizers, one parity and either sign at each length
suffice for the independently defined periodic-density equivalent. -/
theorem canonical {k : ℕ} (hk : 3≤k) (A B : ℕ→Finset ℕ) (e : ℕ→ℕ)
    (fitA : ∀n,A n⊆range n) (fitB : ∀n,B n⊆range n)
    (af : ∀n,APFree k (A n)) (bf : ∀n,APFree k (B n)) (ep : ∀n,e n≤1)
    (near : Tendsto (fun n : ℕ=>(((A n).card:ℝ)+(B n).card)/(2*r k n)) atTop (𝓝 1))
    (few : Tendsto (fun n : ℕ=>(support (A n) (B n) (e n):ℝ)/n) atTop (𝓝 0)) :
    (fun n : ℕ=>(r k n:ℝ)) ~[atTop] (fun n : ℕ=>(n:ℝ)*rho k n) := by
  let H (n : ℕ) := support (A n) (B n) (e n)+1
  have sub : Tendsto (fun n : ℕ=>(H n:ℝ)/n) atTop (𝓝 0) := by
    simpa only [H,Nat.cast_add,Nat.cast_one,add_div,add_zero] using few.add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  have shrink := Erdos142DifferenceCriterion.small_windows hk H sub
  have lower := near.sub ((tendsto_const_nhds (x:=(2:ℝ))).mul shrink)
  apply (canonical_iff_doubling hk).mpr
  apply Tendsto.squeeze' (by simpa using lower) tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n pos
    have rp : 0<(r k n:ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) pos
    have bound : ((A n).card:ℝ)+(B n).card ≤ (r k (2*n):ℝ)+4*r k (H n) := by
      have b := two_signs hk (ep n) (fitA n) (fitB n) (af n) (bf n)
      rw [←two_mul] at b
      exact_mod_cast b
    change (((A n).card:ℝ)+(B n).card)/(2*r k n) - 2*((r k (H n):ℝ)/r k n) ≤
      (r k (2*n):ℝ)/(2*r k n)
    field_simp [rp.ne']
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n pos
    have rp : 0<(r k n:ℝ) := by exact_mod_cast r_pos (by omega : 2≤k) pos
    apply (div_le_iff₀ (show 0<2*(r k n:ℝ) by positivity)).mpr
    simp only [one_mul,two_mul]
    exact_mod_cast r_add_le k n n (by omega)

end Erdos142CrossSumGrowth
