import Erdos142FiniteDilation
import Erdos142ScaleCurvature

/-! # Exact future density records of progression-free sets

Subadditivity realizes every future supremum in a finite interval. At an
actual forward record, one can leave a remainder as long as the original
record when partitioning a larger interval. This avoids any loss independent
of its normalized deficit. -/
noncomputable section
namespace Erdos142RecordDilation

open Finset Filter Real Erdos142General Erdos142General.Periodic
open scoped Topology Asymptotics

/-- The maximal density on [n,2n) is already the maximal density at every
length at least n. -/
theorem exists_record {k n : ℕ} (hk : 3≤k) (hn : 0<n) :
    ∃ z∈Ico n (2*n), ∀u : ℕ, n≤u → density k u≤density k z := by
  classical
  obtain ⟨z,zmem,maximal⟩ := (Ico n (2*n)).exists_max_image (density k)
    (show (Ico n (2*n)).Nonempty from ⟨n,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩)
  refine ⟨z,zmem,?_⟩
  intro u hu
  let j := u/n-1
  let b := n+u%n
  have div := Nat.div_add_mod' u n
  have pos : 0<u/n := Nat.div_pos hu hn
  have part : j*n+b=u := by
    have v : u/n=j+1 := by dsimp [j]; omega
    rw [v,Nat.succ_mul] at div
    dsimp [b]
    omega
  have remainder := Nat.mod_lt u hn
  have bm : b∈Ico n (2*n) := mem_Ico.mpr ⟨by dsimp [b];omega,by dsimp [b];omega⟩
  have low := maximal n (mem_Ico.mpr ⟨le_rfl,by omega⟩)
  have high := maximal b bm
  have bp : 0<b := by dsimp [b]; omega
  have ln : (r k n:ℝ) ≤ density k z*n := (div_le_iff₀ (by exact_mod_cast hn)).mp low
  have lb : (r k b:ℝ) ≤ density k z*b := (div_le_iff₀ (by exact_mod_cast bp)).mp high
  have count := (r_add_le k (j*n) b (by omega)).trans (Nat.add_le_add_right (Erdos142SubThreshold.multiples hk j n) _)
  rw [part] at count
  have coeff := mul_le_mul_of_nonneg_left ln (Nat.cast_nonneg j : (0:ℝ)≤j)
  have uEq : (j:ℝ)*n+b=u := by exact_mod_cast part
  apply (div_le_iff₀ (by exact_mod_cast (hn.trans_le hu))).mpr
  rw [←uEq]
  linarith only [coeff,lb,(show (r k u:ℝ)≤j*r k n+r k b by exact_mod_cast count)]

def record (k n : ℕ) : ℕ := if h : 3≤k ∧ 0<n then (exists_record h.1 h.2).choose else n

def envelope (k n : ℕ) : ℝ := density k (record k n)

theorem record_spec {k n : ℕ} (hk : 3≤k) (hn : 0<n) :
    n≤record k n ∧ record k n<2*n ∧ ∀u, n≤u → density k u≤envelope k n := by
  unfold envelope record
  rw [dite_eq_left ⟨hk,hn⟩]
  obtain ⟨mem,sup⟩ := (exists_record hk hn).choose_spec
  exact ⟨(mem_Ico.mp mem).1,(mem_Ico.mp mem).2,sup⟩

theorem antitone {k n m : ℕ} (hk : 3≤k) (hn : 0<n) (nm : n≤m) : envelope k m≤envelope k n :=
  (record_spec hk hn).2.2 _ (nm.trans (record_spec hk (hn.trans_le nm)).1)

theorem positive {k n : ℕ} (hk : 3≤k) (hn : 0<n) : 0<envelope k n :=
  density_pos (by omega) (hn.trans_le (record_spec hk hn).1)

/-- Partition v into copies of u and one remainder of length in [z,z+u).
All these blocks obey the same sharp density bound. -/
theorem anchored {k z u v : ℕ} (hk : 3≤k) (zp : 0<z) (zu : z≤u) (room : 2*(z+u)≤v)
    (peak : ∀s, z≤s → density k s≤density k z) :
    density k z-density k u ≤ 2*(density k z-density k v) := by
  let j := (v-z)/u
  let b := z+(v-z)%u
  have up := zp.trans_le zu
  have vp : 0<v := by omega
  have div := Nat.div_add_mod' (v-z) u
  have rem := Nat.mod_lt (v-z) up
  have part : j*u+b=v := by dsimp [j,b]; omega
  have weight : v≤2*(j*u) := by dsimp [j]; omega
  have bz : z≤b := by dsimp [b]; omega
  have bp := zp.trans_le bz
  have rb : (r k b:ℝ) ≤ density k z*b := (div_le_iff₀ (by exact_mod_cast bp)).mp (peak b bz)
  have count := (r_add_le k (j*u) b (by omega)).trans (Nat.add_le_add_right (Erdos142SubThreshold.multiples hk j u) _)
  rw [part] at count
  have weighted : (r k v:ℝ) ≤ (j:ℝ)*r k u+r k b := by exact_mod_cast count
  have eqU : (r k u:ℝ)=u*density k u := by unfold density; field_simp
  have eqV : (r k v:ℝ)=v*density k v := by unfold density; field_simp
  rw [eqU,eqV] at weighted
  have eqn : (j:ℝ)*u+b=v := by exact_mod_cast part
  have scale := mul_le_mul_of_nonneg_right (show (v:ℝ) ≤ 2*((j:ℝ)*u) by exact_mod_cast weight)
    (sub_nonneg.mpr (peak u zu))
  apply le_of_mul_le_mul_left (a:=(v:ℝ)) _ (by exact_mod_cast vp)
  nlinarith only [scale,weighted,rb,congrArg (· * density k z) eqn]

theorem anchored_envelope {k z u m : ℕ} (hk : 3≤k) (zp : 0<z) (zu : z≤u) (room : 2*(z+u)≤m)
    (peak : ∀s, z≤s → density k s≤density k z) :
    density k z-density k u ≤ 2*(density k z-envelope k m) := by
  apply anchored hk zp zu _ peak
  exact room.trans (record_spec hk (by omega : 0<m)).1

theorem log_cover {k u m : ℕ} (hk : 3≤k) (up : 0<u) (mp : 0<m) :
    log (envelope k m)-log (density k u)≤(u:ℝ)/m := by
  let v := record k m
  have mv : m≤v := (record_spec hk mp).1
  have bound := log_padding (k:=k) (by omega) (mp.trans_le mv) u
  have base := log_le_log (rho_pos (k:=k) (by omega) u) (at_same_length (by omega) up)
  have up' : (u:ℝ)/v≤u/m := div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast mp) (by exact_mod_cast mv)
  change log (density k v)-log (density k u)≤_
  linarith

theorem log_succ {k n : ℕ} (hk : 3≤k) (hn : 0<n) :
    log (envelope k n)-log (envelope k (n+1))≤1/(n:ℝ) := by
  by_cases equal : record k n=n
  · have hi := (record_spec hk (by omega : 0<n+1)).2.2 (n+1) le_rfl
    have mono := r_mono k (Nat.le_succ n)
    have np : (0:ℝ)<n := by exact_mod_cast hn
    have dpos := density_pos (k:=k) (by omega) hn
    have npos := density_pos (k:=k) (by omega) (by omega : 0<n+1)
    have up := log_le_log npos hi
    have grow := log_le_log (show (0:ℝ)<r k n by exact_mod_cast (r_pos (k:=k) (by omega) hn))
      (show (r k n:ℝ)≤r k (n+1) by exact_mod_cast mono)
    unfold envelope
    rw [equal]
    change log (density k n)-log (density k (record k (n+1)))≤_
    have logn : log ((n:ℝ)+1)-log (n:ℝ)≤1/(n:ℝ) := by
      rw [←log_div (by positivity) np.ne']
      have := log_le_sub_one_of_pos (div_pos (show 0<(n:ℝ)+1 by positivity) np)
      field_simp at this ⊢
      linarith
    unfold density at dpos npos
    unfold density
    rw [log_div (by exact_mod_cast (r_pos (k:=k) (by omega) hn).ne') np.ne']
    change log (density k (n+1))≤_ at up
    rw [show log (density k (n+1)) = log (r k (n+1):ℝ)-log (↑n+1:ℝ) by
      unfold density
      rw [log_div (by exact_mod_cast (r_pos (k:=k) (by omega) (by omega : 0<n+1)).ne') (by positivity)]
      push_cast
      rfl] at up
    change _≤log (density k (record k (n+1))) at up
    change log (r k n:ℝ)-log (n:ℝ)-log (density k (record k (n+1)))≤_
    linarith
  · have nl : n+1≤record k n := by have := (record_spec hk hn).1; omega
    have inc := log_le_log (positive hk hn) ((record_spec hk (by omega : 0<n+1)).2.2 _ nl)
    linarith [show (0:ℝ)≤1/(n:ℝ) by positivity]

/-- A dilation approaching n ↦ (1 + 1/d)n, rounded strictly upwards. -/
def next (d n : ℕ) := n+n/d+1

def loss (k d n : ℕ) : ℝ := log (envelope k n)-log (envelope k (next d n))

private theorem next_mono (d : ℕ) : Monotone (next d) := by
  intro n m h
  dsimp [next]
  have div : n/d≤m/d := Nat.div_le_div_right h
  omega

private theorem next_bounds (d n : ℕ) (hn : 0<n) : n+1≤next d n ∧ next d n≤3*n := by
  have bound := Nat.div_le_self n d
  have pos := Nat.zero_le (n/d)
  dsimp [next]
  constructor <;> omega

private def iter (d : ℕ) : ℕ → ℕ → ℕ
  | 0,n => n
  | j+1,n => next d (iter d j n)

private theorem iter_ge (d j n : ℕ) : n+j*(n/d+1)≤ iter d j n := by
  induction j with
  | zero => simp [iter]
  | succ j ih =>
    have lower : n≤ iter d j n := by omega
    have div : n/d≤ iter d j n/d := Nat.div_le_div_right lower
    simp only [iter,next,Nat.succ_mul]
    omega

private theorem iter_hi (d j n : ℕ) (hn : 0<n) : iter d j n≤3^j*n := by
  induction j with
  | zero => simp [iter]
  | succ j ih =>
    have ge := iter_ge d j n
    have pos : 0< iter d j n := by omega
    exact ((next_bounds _ _ pos).2.trans (Nat.mul_le_mul_left 3 ih)).trans_eq (by ring)

private theorem iter_add (d j i n : ℕ) : iter d (j+i) n=iter d i (iter d j n) := by
  induction i with
  | zero => simp [iter]
  | succ i ih => exact congrArg (next d) ih

private theorem iter_double (d j n : ℕ) (hd : 0<d) : 2^j*n≤ iter d (d*j) n := by
  induction j with
  | zero => simp [iter]
  | succ j ih =>
    let m := iter d (d*j) n
    have expansion := iter_ge d d m
    have div := Nat.div_add_mod m d
    have rem := Nat.mod_lt m hd
    rw [Nat.mul_add,Nat.mul_one] at expansion
    rw [Nat.mul_succ,iter_add,pow_succ']
    change (2*2^j)*n≤ iter d d m
    have twice := Nat.mul_le_mul_left 2 ih
    change 2*(2^j*n)≤2*m at twice
    rw [Nat.mul_assoc]
    omega

private theorem sum_losses {k d n : ℕ} (j : ℕ) :
    (∑i∈range j,loss k d (iter d i n)) = log (envelope k n)-log (envelope k (iter d j n)) := by
  induction j with
  | zero => simp [iter]
  | succ j ih => rw [sum_range_succ,ih]; simp only [loss,iter]; ring

/-- Completely quiet multiplicative intervals for the forward envelope,
uniformly over all their integer starting lengths. -/
theorem quiet {k : ℕ} (hk : 3≤k) (d D M : ℕ) {e : ℝ} (ep : 0<e) :
    ∃ n, M≤n ∧ 0<n ∧ ∀u, n≤u → u≤D*n → loss k d u<e := by
  obtain ⟨a,ha⟩ := exists_nat_gt (2/e)
  have ap : 0<a := by exact_mod_cast (show 0<(a:ℝ) by linarith [div_pos (by norm_num : (0:ℝ)<2) ep])
  obtain ⟨V,hV⟩ := pow_unbounded_of_one_lt (3*D*a:ℕ) (by decide : 1<(2:ℕ))
  obtain ⟨b,bM,bp,near⟩ := Erdos142FiniteDilation.quiet_dyadic hk V M (e:=e/2) (by positivity)
  refine ⟨a*b,bM.trans (Nat.le_mul_of_pos_left _ ap),by positivity,?_⟩
  intro u hu hi
  have up : 0<u := lt_of_lt_of_le (by positivity : 0<a*b) hu
  have vp : 0<2^V*b := by positivity
  have front := log_cover hk bp up
  have far : next d u≤2^V*b := calc
    next d u≤3*u := (next_bounds _ _ up).2
    _ ≤ 3*(D*(a*b)) := Nat.mul_le_mul_left _ hi
    _ = (3*D*a)*b := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hV.le
  have back := log_le_log (density_pos (k:=k) (by omega) vp)
    ((record_spec hk (by have := (next_bounds d u up).1; omega : 0<next d u)).2.2 _ far)
  have tiny : (b:ℝ)/u ≤ 1/(a:ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast up) (by exact_mod_cast ap)]
    simpa [mul_comm] using (show (a:ℝ)*b≤u by exact_mod_cast hu)
  have ea : 1/(a:ℝ)<e/2 := by
    have huge := (div_lt_iff₀ ep).mp ha
    rw [div_lt_div_iff₀ (by exact_mod_cast ap) (by norm_num)]
    linarith
  unfold loss
  linarith

/-- A doubling deficit recurring at arbitrarily large lengths forces a
fixed positive forward-envelope drop at any fixed rational dilation 1+1/d. -/
theorem recurrent {k : ℕ} (hk : 3≤k) (d : ℕ) (hd : 0<d) {e : ℝ} (ep : 0<e)
    (bad : ∀M : ℕ, ∃n≥M, e≤doublingLoss k n) :
    ∃ η : ℝ, 0<η ∧ ∀M : ℕ, ∃n≥M, η≤loss k d n := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (4/e) (by norm_num : 1<(2:ℝ))
  let K := d*(J+1)
  have kp : 0<K := by dsimp [K]; positivity
  refine ⟨e/(2*K),by positivity,?_⟩
  intro M
  obtain ⟨n,ng,initial⟩ := bad (max M 1)
  have np : 0<n := by omega
  let v := iter d K n
  have reach : 2^(J+1)*n≤v := iter_double d (J+1) n hd
  have vp : 0<v := lt_of_lt_of_le (by positivity) reach
  have cover := log_cover hk (show 0<2*n by omega) vp
  have near := log_le_log (density_pos (k:=k) (by omega) np) ((record_spec hk np).2.2 n le_rfl)
  have tiny : ((2*n:ℕ):ℝ)/v < e/2 := by
    have h2 : (4:ℝ)/e<2^(J+1) := hJ.trans_le (by rw [pow_succ]; nlinarith [show (0:ℝ)<2^J by positivity])
    have huge := (div_lt_iff₀ ep).mp h2
    have rv : (2:ℝ)^(J+1)*n≤v := by exact_mod_cast reach
    have vp' : (0:ℝ)<v := by exact_mod_cast vp
    rw [div_lt_div_iff₀ vp' (by norm_num)]
    push_cast
    nlinarith only [mul_lt_mul_of_pos_right huge (show (0:ℝ)<n by exact_mod_cast np),
      mul_le_mul_of_nonneg_right rv ep.le]
  have lower : e/2 < log (envelope k n)-log (envelope k v) := by
    unfold doublingLoss at initial
    linarith
  by_contra! no
  have total := sum_le_sum (s:=range K) (fun i _ =>
    (no (iter d i n) (by have := iter_ge d i n; omega)).le)
  rw [sum_losses,sum_const,card_range,nsmul_eq_mul] at total
  have eq : (K:ℝ)*(e/(2*K))=e/2 := by field_simp
  rw [eq] at total
  exact (not_lt.mpr total) lower

private theorem last_bad {k : ℕ} (hk : 3≤k) (d L M : ℕ) (wide : 2≤L) {e : ℝ} (ep : 0<e)
    (bad : ∀M : ℕ, ∃n≥M, e≤loss k d n) :
    ∃n≥M, 0<n ∧ e≤loss k d n ∧ loss k d n≤2*e ∧ ∀u, n<u → u≤L*n → loss k d u<e := by
  classical
  obtain ⟨a,ha⟩ := exists_nat_gt (1/e)
  obtain ⟨b,big,badB⟩ := bad (max M (max a 1))
  obtain ⟨v,bv,vp,silent⟩ := quiet hk d L (b+1) ep
  let S := (Icc b v).filter (fun n => e≤loss k d n)
  have bm : b∈S := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,badB⟩
  let n := S.max' ⟨b,bm⟩
  have nm := S.max'_mem ⟨b,bm⟩
  change n∈S at nm
  obtain ⟨fit,hit⟩ := mem_filter.mp nm
  obtain ⟨start,stop⟩ := mem_Icc.mp fit
  have np : 0<n := by omega
  have after (u : ℕ) (up : n<u) (endpt : u≤L*n) : loss k d u<e := by
    by_cases before : u≤v
    · by_contra! weak
      have um : u∈S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,before⟩,weak⟩
      exact (not_lt.mpr (S.le_max' _ um)) up
    · exact silent u (by omega) (endpt.trans (Nat.mul_le_mul_left L stop))
  have nextLoss := after (n+1) (by omega) (by have := Nat.mul_le_mul_right n wide; omega)
  have lp := log_succ hk np
  have nextN := (next_bounds d n np).1
  have mono := log_le_log (positive hk (show 0<next d (n+1) from Nat.succ_pos _))
    (antitone hk (by omega : 0<next d n) (next_mono d (Nat.le_succ n)))
  have reciprocal : 1/(n:ℝ)<e := by
    have huge := (div_lt_iff₀ ep).mp ha
    have an : (a:ℝ)≤n := by exact_mod_cast (show a≤n by omega)
    rw [div_lt_iff₀ (by exact_mod_cast np)]
    nlinarith only [huge,mul_le_mul_of_nonneg_right an ep.le]
  refine ⟨n,by omega,np,hit,?_,after⟩
  unfold loss at nextLoss ⊢
  linarith

private theorem record_at_drop {k d n : ℕ} (hk : 3≤k) (hn : 0<n) {e : ℝ} (ep : 0<e)
    (bad : e≤loss k d n) : record k n<next d n := by
  by_contra! large
  have bounds := next_bounds d n hn
  have le := (record_spec hk (by omega : 0<next d n)).2.2 _ large
  have logs := log_le_log (positive hk hn) le
  unfold loss at bad
  linarith

/-- A recurring envelope drop yields exact future record maximizers whose
densities at every later length and throughout a compact collar obey the
two estimates simultaneously. -/
theorem record_window {k : ℕ} (hk : 3≤k) (d M J : ℕ) (hd : 0<d) (amp : 6*(M+1)≤2^J)
    {e : ℝ} (ep : 0<e) (bad : ∀N : ℕ, ∃n≥N, e≤loss k d n) (N : ℕ) :
    ∃z≥N, 0<z ∧ (∀u, z≤u → density k u≤density k z) ∧
      (∀u, next d z≤u → density k u≤exp (-e)*density k z) ∧
      ∀u, z≤u → u≤M*z → (1-4*(d:ℝ)*J*e)*density k z≤density k u := by
  let K := d*J
  let L := max 2 (3^K)
  obtain ⟨n,nN,np,first,first',after⟩ := last_bad hk d L N (le_max_left ..) ep bad
  let z := record k n
  let v := iter d K n
  have nz : n≤z := (record_spec hk np).1
  have zp := np.trans_le nz
  have peak (s : ℕ) (sz : z≤s) : density k s≤density k z := (record_spec hk np).2.2 _ (nz.trans sz)
  have fitz := record_at_drop hk np ep first
  change z<next d n at fitz
  have zmax : z≤3*n := fitz.le.trans (next_bounds _ _ np).2
  have vge : 2^J*n≤v := iter_double d J n hd
  have vp : 0<v := (by positivity : 0<2^J*n).trans_le vge
  have loss_step (i : ℕ) (hi : i<K) : loss k d (iter d i n)≤2*e := by
    by_cases zero : i=0
    · subst i; exact first'
    · have near := iter_ge d i n
      have lt : n< iter d i n := by
        have pd : 0 < i*(n/d+1) := Nat.mul_pos (Nat.pos_of_ne_zero zero) (Nat.succ_pos _)
        omega
      have ib : 3^i≤3^K := Nat.pow_le_pow_right (by decide) hi.le
      have endpt := (iter_hi d i n np).trans (Nat.mul_le_mul_right n (ib.trans (le_max_right 2 _)))
      exact (after _ lt endpt).le.trans (by linarith)
  have total := sum_le_sum (s:=range K) (fun i hi => loss_step i (mem_range.mp hi))
  rw [sum_losses,sum_const,card_range,nsmul_eq_mul] at total
  change log (density k z)-log (envelope k v) ≤ (K:ℝ)*(2*e) at total
  refine ⟨z,nN.trans nz,zp,peak,?_,?_⟩
  · intro u hu
    have ufit := (next_mono d nz).trans hu
    have nn := next_bounds d n np
    have up : 0<u := by omega
    have upper := (record_spec hk (by omega : 0<next d n)).2.2 u ufit
    have logs := log_le_log (density_pos (k:=k) (by omega) up) upper
    unfold loss at first
    change e≤log (density k z)-log (envelope k (next d n)) at first
    calc
      density k u = exp (log (density k u)) := (exp_log (density_pos (by omega) up)).symm
      _ ≤ exp (-e+log (density k z)) := exp_le_exp.mpr (by linarith)
      _ = _ := by rw [exp_add,exp_log (density_pos (by omega) zp)]
  · intro u zu um
    have room : 2*(z+u)≤v := calc
      2*(z+u)≤2*(z+M*z) := by omega
      _ = 2*(M+1)*z := by ring
      _ ≤ 2*(M+1)*(3*n) := Nat.mul_le_mul_left _ zmax
      _ = (6*(M+1))*n := by ring
      _ ≤ 2^J*n := Nat.mul_le_mul_right n amp
      _ ≤ v := vge
    have control := anchored_envelope hk zp zu room peak
    have Z := density_pos (k:=k) (by omega) zp
    have E := positive hk vp
    have entropy := log_le_sub_one_of_pos (div_pos E Z)
    rw [log_div E.ne' Z.ne'] at entropy
    have bound : (1-(K:ℝ)*(2*e))*density k z ≤ envelope k v := by
      apply (le_div_iff₀ Z).mp
      linarith
    dsimp [K] at bound
    push_cast at bound
    nlinarith only [bound,control]

/-- Failure of the periodic all-length equivalent forces simultaneous small
but persistent losses at every dilation in any prescribed compact interval
above one, on a sequence of exact forward density records. -/
theorem failure {k : ℕ} (hk : 3≤k)
    (failed : ¬((fun n : ℕ => (r k n:ℝ)) ~[atTop] (fun n : ℕ => (n:ℝ)*rho k n)))
    (d M J : ℕ) (hd : 0<d) (amp : 6*(M+1)≤2^J) :
    ∃η : ℝ, 0<η ∧ ∀e, 0<e → e≤η → ∀N : ℕ,
      ∃z≥N, 0<z ∧ (∀u, z≤u → density k u≤density k z) ∧
        (∀u, next d z≤u → density k u≤exp (-e)*density k z) ∧
        ∀u, z≤u → u≤M*z → (1-4*(d:ℝ)*J*e)*density k z≤density k u := by
  have recurrent_initial : ∃γ : ℝ, 0<γ ∧ ∀N : ℕ, ∃n≥N, γ≤doublingLoss k n := by
    by_contra! no
    apply failed
    apply (Erdos142ScaleCurvature.canonical_iff hk).mpr
    intro ε pos
    obtain ⟨b,hb⟩ := no ε pos
    filter_upwards [eventually_ge_atTop (max b 1)] with n hn
    have small := hb n (by omega)
    have later := doublingLoss_nonneg (k:=k) (n:=2*n) (by omega) (by omega)
    linarith
  obtain ⟨γ,gp,gbad⟩ := recurrent_initial
  obtain ⟨η,ηp,ηbad⟩ := recurrent hk d hd gp gbad
  refine ⟨η,ηp,?_⟩
  intro e ep ee N
  apply record_window hk d M J hd amp ep _ N
  intro b
  obtain ⟨n,nb,hit⟩ := ηbad b
  exact ⟨n,nb,ee.trans hit⟩

/-- An escape from arbitrarily narrow intermediate losses at each true
forward record suffices for the independently defined periodic equivalent.
The witnessing dilation can vary with the record and the tolerance. -/
theorem adaptive {k d M : ℕ} (hk : 3≤k) (hd : 0<d) {δ : ℝ} (δp : 0<δ)
    (escape : ∀t : ℝ, 0<t → ∀ᶠ z : ℕ in atTop,
      (∀v, z≤v → density k v≤density k z) →
      ∃u, next d z≤u ∧ u≤M*z ∧
        ((1-t)*density k z≤density k u ∨ density k u≤(1-δ)*density k z)) :
    (fun n : ℕ => (r k n:ℝ)) ~[atTop] (fun n : ℕ => (n:ℝ)*rho k n) := by
  by_contra failed
  obtain ⟨J,amp⟩ := pow_unbounded_of_one_lt (6*(M+1):ℕ) (by decide : 1<(2:ℕ))
  obtain ⟨η,ηp,windows⟩ := failure hk failed d M J hd amp.le
  let C : ℝ := 4*d*J
  have Cp : 0≤C := by dsimp [C]; positivity
  let e := min η (δ/(C+1))
  have ep : 0<e := lt_min ηp (div_pos δp (by positivity))
  have loss_lt : C*e<δ := by
    have := (le_div_iff₀ (by linarith : 0<C+1)).mp (min_le_right η (δ/(C+1)))
    change e*(C+1)≤δ at this
    linarith
  have strict : exp (-e)<1 := by rw [exp_lt_one_iff]; linarith
  let t := (1-exp (-e))/2
  have tp : 0<t := by dsimp [t]; linarith
  obtain ⟨N,fromN⟩ := eventually_atTop.mp (escape t tp)
  obtain ⟨z,large,zp,recorded,dropped,near⟩ := windows e ep (min_le_left ..) N
  obtain ⟨u,uz,um,nearIdeal | far⟩ := fromN z large recorded
  · have pos := density_pos (k:=k) (by omega) zp
    have upper := dropped u uz
    have gap : exp (-e)<1-t := by dsimp [t]; linarith
    exact (not_lt.mpr (nearIdeal.trans upper)) (mul_lt_mul_of_pos_right gap pos)
  · have nzu : z≤u := by have := (next_bounds d z zp).1; omega
    have lower := near u nzu um
    change (1-C*e)*density k z≤density k u at lower
    have gap : 1-δ<1-C*e := by linarith
    exact (not_lt.mpr (lower.trans far))
      (mul_lt_mul_of_pos_right gap (density_pos (by omega) zp))

/-- A later length whose density is still a fraction α of the base density
limits how large a period-padding width can be near optimal at the base. -/
theorem guard_width {k n m D : ℕ} (hk : 3≤k) (hn : 0<n) (hm : 0<m) (α ε : ℝ)
    (later : α*density k n≤density k m)
    (pad : ((n:ℝ)+D)*rho k D≤(1+ε)*r k n) :
    (α*m-(1+ε)*n)*D ≤ (1+ε-α)*n*m := by
  have npos : (0:ℝ)<n := by exact_mod_cast hn
  have mpos : (0:ℝ)<m := by exact_mod_cast hm
  have den := density_pos (k:=k) (by omega) hn
  have em : (r k m:ℝ)=density k m*m := by unfold density; field_simp
  have en : (r k n:ℝ)=density k n*n := by unfold density; field_simp
  have periodic := unrestricted_lower (k:=k) (D:=D) (n:=m) (by omega) (by omega)
  push_cast at periodic
  have p := (div_le_iff₀ (by positivity : 0<(m:ℝ)+D)).mp periodic
  rw [em] at p
  rw [en] at pad
  have large := mul_le_mul_of_nonneg_right later mpos.le
  have a := mul_le_mul_of_nonneg_right (large.trans p) (by positivity : 0≤(n:ℝ)+D)
  have b := mul_le_mul_of_nonneg_right pad (by positivity : 0≤(m:ℝ)+D)
  apply le_of_mul_le_mul_left (a:=density k n) _ den
  nlinarith only [a,b]

end Erdos142RecordDilation
