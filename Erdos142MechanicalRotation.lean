import Erdos142PeriodicDensity
import Mathlib.Tactic

/-! # Changing a periodic progression cutoff with a rational rotation

The chart at time `n` has numerator `z + n*u`, source residue `⌊z/v⌋ mod d`,
and phase `z mod v`. A physical progression of step `h` has source offsets
`⌊(r+j*u*h)/v⌋`. An affine list of offsets is excluded by the source cap.
Each remaining list can be covered at its starting residue and phase. Averaging
the starting chart permits arbitrary numerators, including nonunits.
-/

namespace Erdos142MechanicalRotation
open Finset Erdos142General.Periodic

/-- Integer displacement in the source chart after `j` steps. -/
def offset (v r t j : ℕ) : ℕ := (r+j*t)/v

/-- Only the residual part of a rational rotation creates a nonlinear offset. -/
theorem offset_parts {v : ℕ} (hv : 0<v) (r t j : ℕ) :
    offset v r t j=j*(t/v)+(r+j*(t%v))/v := by
  have hj : r+j*t=(r+j*(t%v))+v*(j*(t/v)) := by
    conv_lhs => rw [←Nat.div_add_mod t v]
    ring
  rw [offset,hj,Nat.add_mul_div_left _ _ hv,add_comm]

/-- An offset list that fails to form an integer progression. -/
def Bent (k v r t : ℕ) : Prop := ¬∀ j<k, offset v r t j=j*offset v r t 1

private def encode {d : ℕ} (v : ℕ) (x : (_a : ZMod d) × ℕ) : ZMod (d*v) :=
  ((x.1.val*v+x.2 : ℕ) : ZMod (d*v))

private theorem decode_encode {d v : ℕ} [NeZero d] (hv : 0<v)
    (x : (_a : ZMod d) × ℕ) (hr : x.2<v) :
    ((encode v x).val/v : ZMod d)=x.1 ∧ (encode v x).val%v=x.2 := by
  have bound : x.1.val*v+x.2<d*v := by
    calc
      _ < (x.1.val+1)*v := by rw [Nat.add_mul,one_mul]; omega
      _ ≤ d*v := Nat.mul_le_mul_right v (ZMod.val_lt x.1)
  unfold encode
  rw [ZMod.val_natCast_of_lt bound,add_comm _ x.2,Nat.add_mul_div_right _ _ hv,
    Nat.div_eq_of_lt hr,zero_add,ZMod.natCast_zmod_val,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hr]
  exact ⟨rfl,rfl⟩

private theorem decode_progression {d v : ℕ} [NeZero d] [NeZero (d*v)] (hv : 0<v)
    (z : ZMod (d*v)) (j t : ℕ) :
    (((z+((j*t : ℕ):ZMod (d*v))).val/v:ℕ):ZMod d)=
      (z.val/v:ℕ)+(offset v (z.val%v) t j:ZMod d) := by
  rw [←ZMod.natCast_zmod_val z,←Nat.cast_add,ZMod.val_natCast]
  simp only [ZMod.natCast_zmod_val]
  have hw : (z.val+j*t)=(z.val%v+j*t)+v*(z.val/v) := by
    calc
      z.val+j*t=(v*(z.val/v)+z.val%v)+j*t := by rw [Nat.div_add_mod]
      _ = _ := by ring
  rw [Nat.mod_mul_left_div_self,hw,Nat.add_mul_div_left _ _ hv]
  simp [offset,add_comm]

private theorem chart {p : ℕ} [NeZero p] (u : ℕ) (B : Finset (ZMod p)) :
    ∃ z : ZMod p, B.card≤(univ.filter (fun n : ZMod p => z+u*n∈B)).card := by
  classical
  let C (z : ZMod p) := univ.filter (fun n : ZMod p => z+u*n∈B)
  have shift (n : ZMod p) : (∑ z : ZMod p, if z+u*n∈B then 1 else 0)=B.card := by
    have he := Equiv.sum_comp (Equiv.addRight ((u:ZMod p)*n)) (fun z => if z∈B then 1 else (0:ℕ))
    change (∑ z : ZMod p, if z+u*n∈B then 1 else 0)=(∑ z : ZMod p, if z∈B then 1 else (0:ℕ)) at he
    simpa [sum_boole] using he
  have total : ∑ z, (C z).card = ∑ _ : ZMod p, B.card := by
    have row (z : ZMod p) : (C z).card=∑ n, if z+u*n∈B then 1 else (0:ℕ) := by
      simp only [C,Finset.sum_boole,Nat.cast_id]
    simp_rw [row]
    rw [sum_comm]
    exact sum_congr rfl (fun z _ => shift z)
  by_contra! bad
  exact (ne_of_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun z _ => bad z))) total

/-- Retaining `keep a` phases at source residue `a` gives this lower bound for
the new periodic density. The covering test is required only on bent lists.
The margin conditions exclude a constant source run at either end of the step range. -/
theorem pack {k d v u D : ℕ} (hk : 2≤k) (hd : 0<d) (hv : 0<v)
    (lo : v≤(k-1)*u) (hi : (k-1)*(u*D)+v≤(k-1)*d*v)
    (A : Finset (ZMod d)) (free : CyclicFree k (d-1) d A)
    (keep : ZMod d → Finset ℕ) (fit : ∀a∈A, keep a ⊆ range v)
    (cover : ∀a∈A, ∀r∈keep a, ∀ h, 0<h → h≤D → Bent k v r (u*h) →
      ∃j<k, a+(offset v r (u*h) j:ZMod d)∉A) :
    ∃ C : Finset (ZMod (d*v)), CyclicFree k D (d*v) C ∧ (∑a∈A, (keep a).card)≤C.card := by
  classical
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero (d*v) := ⟨(Nat.mul_pos hd hv).ne'⟩
  let I := A.sigma keep
  let B := I.image (encode v)
  have coord {x : (_a : ZMod d) × ℕ} (hx : x∈I) : x.2<v :=
    mem_range.mp (fit _ (mem_sigma.mp hx).1 (mem_sigma.mp hx).2)
  have inv {z : ZMod (d*v)} (hz : z∈B) :
      ((z.val/v:ℕ):ZMod d)∈A ∧ z.val%v∈keep ((z.val/v:ℕ):ZMod d) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hr⟩ := decode_encode hv x (coord hx)
    rw [ha,hr]
    exact mem_sigma.mp hx
  have inj : Set.InjOn (encode v) (I : Set ((_a : ZMod d) × ℕ)) := by
    rintro ⟨a,r⟩ hx ⟨b,s⟩ hy he
    obtain ⟨ha,hr⟩ := decode_encode hv _ (coord hx)
    obtain ⟨hb,hs⟩ := decode_encode hv _ (coord hy)
    rw [he] at ha hr
    have eq : b=a := hb.symm.trans ha
    have eq' : s=r := hs.symm.trans hr
    cases eq
    cases eq'
    rfl
  have cnt : B.card=∑a∈A,(keep a).card := (card_image_of_injOn inj).trans (card_sigma _ _)
  obtain ⟨z,hcard⟩ := chart u B
  let C := univ.filter (fun n : ZMod (d*v) => z+u*n∈B)
  have safe : CyclicFree k D (d*v) C := by
    intro n h hh hsites
    by_contra ne
    have pos : 0<h := Nat.pos_of_ne_zero ne
    let w := z+(u:ZMod (d*v))*n
    have sites (j : ℕ) (hj : j<k) : w+((j*(u*h):ℕ):ZMod (d*v)) ∈ B := by
      have hx := (mem_filter.mp (hsites j hj)).2
      convert hx using 1
      push_cast
      dsimp [w]
      ring
    have start : w∈B := by simpa using sites 0 (by omega)
    obtain ⟨asite,phase⟩ := inv start
    have path (j : ℕ) (hj : j<k) : (w.val/v:ℕ)+(offset v (w.val%v) (u*h) j:ZMod d)∈A := by
      have hx := (inv (sites j hj)).1
      rwa [decode_progression hv] at hx
    by_cases bend : Bent k v (w.val%v) (u*h)
    · obtain ⟨j,hj,miss⟩ := cover _ asite _ phase h pos hh bend
      exact miss (path j hj)
    · simp only [Bent,not_not] at bend
      let s := offset v (w.val%v) (u*h) 1
      have linear (j : ℕ) (hj : j<k) : offset v (w.val%v) (u*h) j=j*s := bend j hj
      have last := linear (k-1) (by omega)
      have arglo : v≤w.val%v+(k-1)*(u*h) := by
        have := Nat.mul_le_mul_left (k-1) (Nat.le_mul_of_pos_right u pos)
        omega
      have arghi : w.val%v+(k-1)*(u*h)<(k-1)*d*v := by
        have := Nat.mul_le_mul_left (k-1) (Nat.mul_le_mul_left u hh)
        have := Nat.mod_lt w.val hv
        omega
      have slo : 0<s := by
        have hs : 0<(w.val%v+(k-1)*(u*h))/v := Nat.div_pos arglo hv
        change (w.val%v+(k-1)*(u*h))/v=(k-1)*s at last
        by_contra! no
        simp [Nat.eq_zero_of_le_zero no] at last
        omega
      have shi : s<d := by
        have hs := (Nat.div_lt_iff_lt_mul hv).mpr arghi
        change (w.val%v+(k-1)*(u*h))/v=(k-1)*s at last
        rw [last] at hs
        exact Nat.lt_of_mul_lt_mul_left hs
      have vanish := free ((w.val/v:ℕ):ZMod d) s (by omega) (fun j hj => by
        simpa only [←linear j hj] using path j hj)
      omega
  exact ⟨C,safe,cnt ▸ hcard⟩

/-- Retaining `keep a` phases at source residue `a` gives this lower bound for
the new periodic density. The covering test is required only on bent lists.
The margin conditions exclude a constant source run at either end of the step range. -/
theorem transfer {k d v u D : ℕ} (hk : 2≤k) (hd : 0<d) (hv : 0<v)
    (lo : v≤(k-1)*u) (hi : (k-1)*(u*D)+v≤(k-1)*d*v)
    (A : Finset (ZMod d)) (free : CyclicFree k (d-1) d A)
    (keep : ZMod d → Finset ℕ) (fit : ∀a∈A, keep a ⊆ range v)
    (cover : ∀a∈A, ∀r∈keep a, ∀ h, 0<h → h≤D → Bent k v r (u*h) →
      ∃j<k, a+(offset v r (u*h) j:ZMod d)∉A) :
    ((∑a∈A, (keep a).card : ℕ):ℝ)/(d*v:ℕ) ≤ rho k D := by
  obtain ⟨C,safe,hcard⟩ := pack hk hd hv lo hi A free keep fit cover
  have bounded : BddAbove {x : ℝ | ∃ (p : ℕ) (_ : 0<p) (T : Finset (ZMod p)),
      CyclicFree k D p T ∧ x=(T.card:ℝ)/p} := by
    refine ⟨1,?_⟩
    rintro x ⟨p,hp,T,_,rfl⟩
    let _ : NeZero p := ⟨hp.ne'⟩
    apply (div_le_one (by exact_mod_cast hp)).mpr
    exact_mod_cast (by simpa [ZMod.card] using T.card_le_univ : T.card≤p)
  calc
    _ ≤ (C.card:ℝ)/(d*v:ℕ) := div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ _ := le_csSup bounded ⟨d*v,Nat.mul_pos hd hv,C,safe,rfl⟩

namespace Shear

/-- The occupied position of one source residue along the successively rotated blocks. -/
def time (d s a i : ℕ) : ZMod (d*d) := ((d*i+(a+i*s)%d:ℕ):ZMod (d*d))

private theorem periodic (d s a i : ℕ) : time d s a (i%d)=time d s a i := by
  unfold time
  have eq : a+i*s=(a+(i%d)*s)+d*((i/d)*s) := by
    conv_lhs => rw [←Nat.div_add_mod i d]
    ring
  rw [eq,Nat.add_mul_mod_self_left]
  have e : ((d*(i%d):ℕ):ZMod (d*d))=((d*i:ℕ):ZMod (d*d)) := by
    have split : d*i=d*(i%d)+(d*d)*(i/d) := by
      conv_lhs => rw [←Nat.div_add_mod i d]
      ring
    rw [split,Nat.cast_add,Nat.cast_mul (d*d),ZMod.natCast_self,zero_mul,add_zero]
  push_cast at e ⊢
  rw [e]

private theorem edge {d : ℕ} [NeZero d] (s a : ℕ) (i : ZMod d)
    (clean : (a+i.val*s)%d+s<d) :
    time d s a (i+1).val=time d s a i.val+((d+s:ℕ):ZMod (d*d)) := by
  have repr : (i+1).val=(i.val+1)%d := by
    rw [←ZMod.natCast_zmod_val i,←Nat.cast_one,←Nat.cast_add,ZMod.val_natCast,ZMod.natCast_zmod_val]
  rw [repr,periodic]
  unfold time
  have id : (a+(i.val+1)*s)%d=(a+i.val*s)%d+s := by
    rw [Nat.add_mul,one_mul,←add_assoc,←Nat.mod_add_mod,
      Nat.mod_eq_of_lt clean]
  rw [id]
  push_cast
  ring

noncomputable def breaks {d : ℕ} [NeZero d] (s a : ℕ) : Finset (ZMod d) :=
  univ.filter (fun i : ZMod d => d≤(a+i.val*s)%d+s)

/-- There are exactly `s` wrap transitions per period, independently of the
source site and of the greatest common divisor of the shift and block size. -/
theorem card_breaks {d s : ℕ} [NeZero d] (hs : s≤d) (a : ℕ) : (breaks (d:=d) s a).card=s := by
  classical
  have hd : 0<d := NeZero.pos d
  let wrap (i : ℕ) : ℕ := if d≤(a+i*s)%d+s then 1 else 0
  have diff (i : ℕ) : (a+i*s)/d+wrap i=(a+(i+1)*s)/d := by
    have eq : a+(i+1)*s=((a+i*s)%d+s)+d*((a+i*s)/d) := by
      have := Nat.div_add_mod (a+i*s) d
      nlinarith
    rw [eq,Nat.add_mul_div_left _ _ hd,add_comm]
    congr 1
    dsimp [wrap]
    split_ifs with h
    · have sm := Nat.mod_lt (a+i*s) hd
      have b := (Nat.div_lt_iff_lt_mul hd).mpr (show (a+i*s)%d+s<2*d by omega)
      have c := Nat.div_pos h hd
      omega
    · rw [Nat.div_eq_of_lt (by omega)]
  have initialSum (n : ℕ) : a/d+(∑i∈range n,wrap i)=(a+n*s)/d := by
    induction n with
    | zero => simp
    | succ i ih => rw [sum_range_succ,←add_assoc,ih,diff]
  have whole := initialSum d
  rw [Nat.add_mul_div_left _ _ hd] at whole
  have card : (breaks (d:=d) s a).card=∑i∈range d,wrap i := by
    have twice : (∑i:ZMod d,wrap i.val)=∑i∈range d,wrap i := by
      rw [←Fin.sum_univ_eq_sum_range wrap d]
      apply Fintype.sum_equiv (ZMod.finEquiv d).symm.toEquiv
      intro i
      congr 1
      cases d with
      | zero => exact ((NeZero.ne 0) rfl).elim
      | succ d => rfl
    rw [←twice]
    simp only [breaks,wrap,Finset.sum_boole,Nat.cast_id]
  omega

private theorem walk_count {d p k D h : ℕ} [NeZero d] (hk : 0<k) (hh : 0<h) (cut : h≤D)
    (f : ZMod d→ZMod p) (E : Finset (ZMod d)) (move : ∀i∉E, f (i+1)=f i+h)
    {C : Finset (ZMod p)} (free : CyclicFree k D p C) :
    d≤k*(univ.filter (fun i => f i∉C)).card+(k-1)*E.card := by
  classical
  let M := univ.filter (fun i => f i∉C)
  let hits (B : Finset (ZMod d)) (j : ℕ) := B.image (fun i => i-(j:ZMod d))
  have count (B : Finset (ZMod d)) (j : ℕ) : (hits B j).card=B.card :=
    card_image_of_injective _ (fun _ _ eq => sub_left_injective eq)
  have cover : univ⊆(range k).biUnion (hits M) ∪ (range (k-1)).biUnion (hits E) := by
    intro i _
    by_contra fail
    have occ (j : ℕ) (hj : j<k) : f (i+(j:ZMod d))∈C := by
      by_contra no
      apply fail
      exact mem_union_left _ (mem_biUnion.mpr ⟨j,mem_range.mpr hj,
        mem_image.mpr ⟨i+j,mem_filter.mpr ⟨mem_univ _,no⟩,by simp⟩⟩)
    have good (j : ℕ) (hj : j<k-1) : i+(j:ZMod d)∉E := by
      intro bad
      apply fail
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr hj,
        mem_image.mpr ⟨i+j,bad,by simp⟩⟩)
    have ap (j : ℕ) (hj : j<k) : f (i+(j:ZMod d))=f i+((j*h:ℕ):ZMod p) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.cast_succ,←add_assoc,move _ (good j (by omega)),ih (by omega)]
        push_cast
        ring
    have zero := free (f i) h cut (fun j hj => ap j hj ▸ occ j hj)
    omega
  have top := (card_le_card cover).trans (card_union_le _ _)
  have one (B : Finset (ZMod d)) (n : ℕ) : ((range n).biUnion (hits B)).card≤n*B.card := by
    calc
      _ ≤ ∑j∈range n,(hits B j).card := card_biUnion_le
      _ = _ := by simp [count]
  simpa only [Finset.card_univ,ZMod.card,M] using top.trans (Nat.add_le_add (one M k) (one E (k-1)))

/-- At the shifted resonance `d+s`, a blockwise linear rotation must erase
at least `(d-(k-1)*s)/k` out of the `d` copies of *each* source site. -/
theorem lost_in_fiber {d k D s : ℕ} [NeZero d] (hk : 0<k) (hs : s≤d) (cut : d+s≤D)
    {C : Finset (ZMod (d*d))} (free : CyclicFree k D (d*d) C) (a : ℕ) :
    d≤k*(univ.filter (fun i : ZMod d => time d s a i.val∉C)).card+(k-1)*s := by
  have count := walk_count hk (by have := NeZero.pos d; omega : 0<d+s) cut
    (fun i : ZMod d => time d s a i.val) (breaks s a)
    (fun i hi => edge s a i (by simpa [breaks] using hi)) free
  rwa [card_breaks hs] at count

end Shear
end Erdos142MechanicalRotation
