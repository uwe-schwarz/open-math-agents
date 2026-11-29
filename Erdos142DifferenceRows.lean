import Erdos142DifferenceProfile
import Erdos142Summatory

/-! Interleaving reflected and direct copies of a cap on residue rows. -/
namespace Erdos142DifferenceRows
open Finset Erdos142General Erdos142DifferenceProfile Erdos142Erasure

/-- Each nonconstant modular line has a consecutive triple whose endpoint
row labels receive different signs. -/
def Separates (k m : ℕ) (positive : Finset ℕ) : Prop :=
  ∀a∈range m, ∀d∈Ico 1 m, ∃j∈range (k-2),
    ¬((a+j*d)%m∈positive ↔ (a+(j+2)*d)%m∈positive)

private def height (L : ℕ) (positive : Finset ℕ) (i x : ℕ) : ℕ :=
  if i∈positive then x else L-1-x

private def slot (m L : ℕ) (positive : Finset ℕ) (i x : ℕ) : ℕ :=
  m*height L positive i x+i

private theorem res {m : ℕ} (L : ℕ) (positive : Finset ℕ) {i : ℕ} (hi : i<m) (x : ℕ) :
    slot m L positive i x % m=i := by simp [slot,Nat.mod_eq_of_lt hi]

private theorem quotient_gap {m i j l u v w : ℕ} (hp : 0<m) (im : i<m) (jm : j<m) (lm : l<m)
    (mid : m*u+i+(m*w+l)=2*(m*v+j)) :
    -1≤(u:ℤ)+w-2*v ∧ (u:ℤ)+w-2*v≤1 := by
  have eq : (m:ℤ)*u+i+(m*w+l)=2*(m*v+j) := by exact_mod_cast mid
  have h : (m:ℤ)*((u:ℤ)+w-2*v)=2*j-i-l := by linarith
  have j' : (j:ℤ)<m := by exact_mod_cast jm
  have i' : (i:ℤ)<m := by exact_mod_cast im
  have l' : (l:ℤ)<m := by exact_mod_cast lm
  have m' : 0<(m:ℤ) := by exact_mod_cast hp
  have lo := (mul_lt_mul_iff_right₀ m').mp (show (m:ℤ)*(-2)<m*((u:ℤ)+w-2*v) by rw [h]; omega)
  have hi := (mul_lt_mul_iff_right₀ m').mp (show (m:ℤ)*((u:ℤ)+w-2*v)<m*2 by rw [h]; omega)
  omega

/-- Ordinary signed differences from the two specified source caps. -/
def crossDiff (X Y : Finset ℕ) : Finset ℤ :=
  (X ×ˢ Y).image (fun p => (p.1:ℤ)-(p.2:ℤ))

/-- Direct rows may use one cap and reflected rows a different cap. Only
cross-differences enter the loss. -/
theorem packPair {k m N : ℕ} (hk : 3≤k) (mp : 0<m) (positive : Finset ℕ)
    (sep : Separates k m positive) (X Y : Finset ℕ) (fitX : X⊆range N) (fitY : Y⊆range N)
    (capX : APFree k X) (capY : APFree k Y) :
    let H := 3*(crossDiff X Y).card+1
    (∑i∈range m,(if i∈positive then X else Y).card)≤r k (m*N)+r k (m*H)+m*r k H := by
  classical
  let D := crossDiff X Y
  let H := 3*D.card+1
  let L := N+H
  have hp : 0<H := by dsimp [H]; omega
  let signs : Finset ℤ := {(-1:ℤ),0,1}
  let row (i : ℕ) := if i∈positive then X else Y
  have rowcap (i : ℕ) : APFree k (row i) := by dsimp [row]; split <;> assumption
  have rowfit (i : ℕ) : row i⊆range N := by dsimp [row]; split <;> assumption
  let Z (i : ℕ) := (D ×ˢ signs).image (fun p : ℤ×ℤ =>
    ((L:ℤ)-1+(if i∈positive then p.1 else -p.1)+p.2).toNat/2)
  have zs (i : ℕ) : (Z i).card≤H := by
    refine card_image_le.trans ?_
    rw [card_product,show signs.card=3 by decide]
    dsimp [H]; omega
  let loss (t : ℕ) := ∑i∈range m,((shift (row i) t)∩Z i).card
  have total : (∑t∈range H,loss t)≤H*(m*r k H) := calc
    _ = ∑i∈range m,∑t∈range H,((shift (row i) t)∩Z i).card := sum_comm
    _ ≤ ∑_i∈range m,H*r k H := sum_le_sum (fun i _ =>
      (incidences (by omega : 0<k) (rowcap i) (Z i)).trans (Nat.mul_le_mul_right _ (zs i)))
    _ = _ := by simp; ring
  obtain ⟨t,ht,small⟩ := (range H).exists_min_image loss (nonempty_range_iff.mpr hp.ne')
  have pay : loss t≤m*r k H := by
    apply Nat.le_of_mul_le_mul_left _ hp
    apply le_trans _ total
    simpa using sum_le_sum (s:=range H) small
  let C (i : ℕ) := shift (row i) t \ Z i
  have fromC {i x} (xc : x∈C i) : ∃u∈row i,u+t=x := mem_image.mp (mem_sdiff.mp xc).1
  have cf {i x} (xc : x∈C i) : x<L := by
    obtain ⟨u,ua,rfl⟩ := fromC xc
    have := mem_range.mp (rowfit i ua)
    have := mem_range.mp ht
    dsimp [L]; omega
  have block {x y z i v l : ℕ} (ip : i∈positive) (lp : l∉positive)
      (xc : x∈C i) (yc : y∈C v) (zc : z∈C l)
      (gap : -1≤(x:ℤ)+(L-1-z:ℕ)-2*(height L positive v y:ℤ) ∧
        (x:ℤ)+(L-1-z:ℕ)-2*(height L positive v y:ℤ)≤1) : False := by
    have zl := cf zc
    have yl := cf yc
    have ed : (x:ℤ)-z∈D := by
      obtain ⟨u,ua,rfl⟩ := fromC xc
      obtain ⟨w,wa,rfl⟩ := fromC zc
      exact mem_image.mpr ⟨(u,w),mem_product.mpr ⟨by simpa [row,ip] using ua,
        by simpa [row,lp] using wa⟩, by simp⟩
    let e := if v∈positive then (x:ℤ)-z else -((x:ℤ)-z)
    let h := 2*(y:ℤ)-((L:ℤ)-1)-e
    have hh : h∈signs := by
      simp only [signs,mem_insert,mem_singleton]
      by_cases p : v∈positive <;> simp [height,e,h,p] at gap ⊢ <;> omega
    exact (mem_sdiff.mp yc).2 (mem_image.mpr ⟨((x:ℤ)-z,h),mem_product.mpr ⟨ed,hh⟩,by
      change ((L:ℤ)-1+e+h).toNat/2=y
      dsimp [h]; omega⟩)
  let f := fun w : (_ : ℕ) × ℕ => slot m L positive w.1 w.2
  let U := ((range m).sigma C).image f
  have info {z} (zu : z∈U) : ∃i<m, ∃u∈C i,slot m L positive i u=z := by
    obtain ⟨⟨i,u⟩,iu,eq⟩ := mem_image.mp zu
    exact ⟨i,mem_range.mp (mem_sigma.mp iu).1,u,(mem_sigma.mp iu).2,eq⟩
  have bounded : U⊆range (m*L) := by
    intro z zu
    obtain ⟨i,im,u,uc,rfl⟩ := info zu
    have small : height L positive i u+1≤L := by have := cf uc; dsimp [height]; split <;> omega
    have := Nat.mul_le_mul_left m small
    simp only [Nat.mul_add,Nat.mul_one] at this
    apply mem_range.mpr
    dsimp [slot]; omega
  have ends {x y z : ℕ} (xu : x∈U) (yu : y∈U) (zu : z∈U) (line : x+z=2*y) :
      x%m∈positive ↔ z%m∈positive := by
    obtain ⟨i,im,u,uc,rfl⟩ := info xu
    obtain ⟨j,jm,v,vc,rfl⟩ := info yu
    obtain ⟨l,lm,w,wc,rfl⟩ := info zu
    rw [res L positive im,res L positive lm]
    have g := quotient_gap mp im jm lm line
    constructor
    · intro ip
      by_contra lp
      exact block ip lp uc vc wc (by simpa only [height,ip,lp,ite_true,ite_false] using g)
    · intro lp
      by_contra ip
      apply block lp ip wc vc uc
      simpa only [height,ip,lp,ite_true,ite_false,add_comm ((L-1-u:ℕ):ℤ)] using g
  have single (i : ℕ) : APFree k ((C i).image (slot m L positive i)) := by
    have cc : APFree k (C i) := fun a d line => shift_free (by omega : 0<k) (rowcap i) t a d
      (fun j hj => (mem_sdiff.mp (line j hj)).1)
    apply Erdos142SumsetModel.free_image hk cc
    intro u uc v vc w wc line
    simp only [slot,two_mul] at line
    have eq := Nat.mul_left_cancel mp (show m*(height L positive i u+height L positive i w)=
      m*(height L positive i v+height L positive i v) by simp only [Nat.mul_add]; omega)
    have ul := cf uc; have vl := cf vc; have wl := cf wc
    by_cases ip : i∈positive <;> simp [height,ip] at eq <;> omega
  have free : APFree k U := by
    intro a d line
    by_cases zero : d%m=0
    · apply single (a%m) a d
      intro j hj
      obtain ⟨i,im,x,xc,eq⟩ := info (line j hj)
      have ind := congrArg (·%m) eq
      rw [res L positive im,Nat.add_mod,Nat.mul_mod,zero] at ind
      simp at ind
      subst i
      exact mem_image.mpr ⟨x,xc,eq⟩
    · obtain ⟨j,js,bad⟩ := sep (a%m) (mem_range.mpr (Nat.mod_lt _ mp)) (d%m)
        (mem_Ico.mpr ⟨by omega,Nat.mod_lt _ mp⟩)
      have jk := mem_range.mp js
      have e := ends (line j (by omega)) (line (j+1) (by omega)) (line (j+2) (by omega))
        (by ring)
      have mods (i : ℕ) : (a%m+i*(d%m))%m=(a+i*d)%m := by
        rw [Nat.add_mod a,Nat.mul_mod i d,Nat.add_mod (a%m),Nat.mod_mod,Nat.mul_mod i (d%m),Nat.mod_mod]
      exact False.elim (bad (by simpa only [mods] using e))
  have inj : Set.InjOn f (↑((range m).sigma C)) := by
    rintro ⟨i,x⟩ ix ⟨j,y⟩ jy eq
    have im := mem_range.mp (mem_sigma.mp ix).1
    have jm := mem_range.mp (mem_sigma.mp jy).1
    have ind := congrArg (·%m) eq
    change slot m L positive i x%m=slot m L positive j y%m at ind
    rw [res L positive im,res L positive jm] at ind
    change i=j at ind
    subst j
    change m*height L positive i x+i=m*height L positive i y+i at eq
    have loc := Nat.mul_left_cancel mp (Nat.add_right_cancel eq)
    have xl := cf (mem_sigma.mp ix).2
    have yl := cf (mem_sigma.mp jy).2
    have xy : x=y := by
      change x<L at xl
      change y<L at yl
      by_cases ip : i∈positive <;> simp [height,ip] at loc <;> omega
    rw [xy]
  have count := le_r bounded free
  rw [show U.card=((range m).sigma C).card from card_image_of_injOn inj,card_sigma] at count
  have sr (i : ℕ) : (C i).card+((shift (row i) t)∩Z i).card=(row i).card := by
    dsimp only [C]
    rw [card_sdiff_add_card_inter,shift,card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)]
  have split : (∑i∈range m,(C i).card)+loss t=∑i∈range m,(row i).card := by
    dsimp only [loss]
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun i _ => sr i)
  have sub := r_add_le k (m*N) (m*H) (by omega)
  rw [←Nat.mul_add] at sub
  change (∑i∈range m,(row i).card)≤r k (m*N)+r k (m*H)+m*r k H
  rw [←split]
  exact Nat.add_le_add (count.trans sub) pay

/-- The one-cap version charges only the ordinary difference set. -/
theorem pack {k m N : ℕ} (hk : 3≤k) (mp : 0<m) (positive : Finset ℕ)
    (sep : Separates k m positive) (A : Finset ℕ) (fit : A⊆range N) (cap : APFree k A) :
    let H := 3*(diffs A).card+1
    m*A.card≤r k (m*N)+r k (m*H)+m*r k H := by
  simpa [crossDiff,Erdos142DifferenceProfile.diffs] using packPair hk mp positive sep A A fit fit cap cap

/-- A singleton positive row separates one full cycle for every prime at
least five. -/
theorem prime {p k : ℕ} (primeP : p.Prime) (five : 5≤p) (pk : p≤k) :
    Separates k p {0} := by
  let : Fact p.Prime := ⟨primeP⟩
  intro a _ d hd
  obtain ⟨dp,dl⟩ := mem_Ico.mp hd
  have dn : (d:ZMod p)≠0 := by
    intro dz
    have dv := (ZMod.natCast_eq_zero_iff d p).mp dz
    have := Nat.le_of_dvd dp dv
    omega
  let u : ZMod p := -(a:ZMod p)/d
  have ul := u.val_lt
  have iff_zero (j : ℕ) (jp : j<p) : (a+j*d)%p=0 ↔ j=u.val := by
    rw [←Nat.dvd_iff_mod_eq_zero,←ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro eq
      have equal : (j:ZMod p)=u := by
        apply (eq_div_iff dn).mpr
        linear_combination eq
      simpa only [ZMod.val_natCast_of_lt jp] using congrArg ZMod.val equal
    · rintro rfl
      rw [ZMod.natCast_zmod_val]
      dsimp [u]
      field_simp; ring
  by_cases room : u.val+2<p
  · refine ⟨u.val,mem_range.mpr (by omega),?_⟩
    intro same
    have v := same.mp (mem_singleton.mpr ((iff_zero _ ul).mpr rfl))
    have := (iff_zero _ room).mp (mem_singleton.mp v)
    omega
  · have eq : u.val-2+2=u.val := by omega
    refine ⟨u.val-2,mem_range.mpr (by omega),?_⟩
    rw [eq]
    intro same
    have v := same.mpr (mem_singleton.mpr ((iff_zero _ ul).mpr rfl))
    have := (iff_zero _ (by omega : u.val-2<p)).mp (mem_singleton.mp v)
    omega

/-- A prime row construction uses all but one row for Y and gives the
remaining row to any other cap X of the same ambient length. -/
theorem prime_pair {p k N : ℕ} (primeP : p.Prime) (five : 5≤p) (pk : p≤k)
    (X Y : Finset ℕ) (xfit : X⊆range N) (yfit : Y⊆range N)
    (xcap : APFree k X) (ycap : APFree k Y) :
    let H := 3*(crossDiff X Y).card+1
    X.card+(p-1)*Y.card≤r k (p*N)+r k (p*H)+p*r k H := by
  have v := packPair (by omega : 3≤k) primeP.pos {0} (prime primeP five pk) X Y xfit yfit xcap ycap
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero primeP.ne_zero
  simpa [sum_range_succ',Nat.add_comm] using v

/-- A surplus over the output capacity explicitly forces many distinct
cross-differences of the two caps. -/
theorem prime_footprint {p k N s j : ℕ} (primeP : p.Prime) (five : 5≤p) (pk : p≤k)
    (X Y : Finset ℕ) (xfit : X⊆range N) (yfit : Y⊆range N)
    (xcap : APFree k X) (ycap : APFree k Y)
    (surplus : r k (p*N)+s≤X.card+(p-1)*Y.card) (large : (p+1)*r k N<2^j*s) :
    N<3^j*(p*(3*(crossDiff X Y).card+1)) := by
  let H := 3*(crossDiff X Y).card+1
  by_contra! small
  have pos : 0<3^j := pow_pos (by decide) _
  have cut : p*H≤N/3^j := (Nat.le_div_iff_mul_le pos).mpr
    (by simpa only [Nat.mul_comm (p*H) (3^j)] using small)
  have fine := (Nat.mul_le_mul_left (2^j) (r_mono k cut)).trans
    (Erdos142Summatory.small_scale (N:=N) (by omega : 3≤k) j)
  have pay := prime_pair primeP five pk X Y xfit yfit xcap ycap
  change X.card+(p-1)*Y.card≤r k (p*N)+r k (p*H)+p*r k H at pay
  have smallR := Nat.mul_le_mul_left p (r_mono k (Nat.le_mul_of_pos_left H primeP.pos))
  have sBound : s≤(p+1)*r k (p*H) := by rw [Nat.add_one_mul]; omega
  have final := calc
    2^j*s ≤ 2^j*((p+1)*r k (p*H)) := Nat.mul_le_mul_left _ sBound
    _ = (p+1)*(2^j*r k (p*H)) := by ring
    _ ≤ (p+1)*r k N := Nat.mul_le_mul_left _ fine
  omega

/-- A table for length five separates eleven residue rows. -/
theorem eleven : Separates 5 11 {0,1,2,4,7} := by unfold Separates; decide

set_option maxRecDepth 32768 in
/-- A table for length six separates seventeen residue rows. -/
theorem seventeen : Separates 6 17 {0,2,3,4,7,8,9,11} := by unfold Separates; decide

theorem Separates.mono {k k' m : ℕ} {positive : Finset ℕ} (w : Separates k m positive)
    (le : k≤k') : Separates k' m positive := by
  intro a ha d hd
  obtain ⟨j,hj,h⟩ := w a ha d hd
  exact ⟨j,mem_range.mpr (by have := mem_range.mp hj; omega),h⟩

end Erdos142DifferenceRows
