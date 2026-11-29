import Erdos142CarryBands

/-! Stability of radix-insertion matchings under a change of phase. -/
namespace Erdos142PhaseContinuity
open Finset Erdos142General Erdos142DefectPatterns Erdos142InsertedDigit
open scoped Classical

def strip (q s h : ℕ) (A : Finset ℕ) := A.filter fun x=>q≤(x+s)%q+h

private theorem unchanged {q s h x : ℕ} (hq : 0<q) (small : (x+s)%q+h<q) (b : Fin 2) :
    place q (s+h) x b=place q s x b := by
  dsimp [place]
  rw [show x+(s+h)=(x+s)%q+h+q*((x+s)/q) by have := Nat.div_add_mod (x+s) q;omega]
  rw [Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt small,zero_add]

private theorem transport {q s h k : ℕ} (hq : 0<q) (A : Finset ℕ) (T : Finset ℕ)
    (clear : Disjoint T (strip q s h A)) :
    T∈witnesses k q s A ↔ T∈witnesses k q (s+h) A := by
  classical
  simp only [witnesses,mem_filter]
  constructor <;> rintro ⟨sub,x,rfl,b,a,d,nd,hit⟩ <;> refine ⟨sub,x,rfl,b,a,d,nd,?_⟩ <;>
    intro j hj
  all_goals
    have jm : x j∈support k x := mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩
    have nh := disjoint_left.mp clear jm
    have notHit : (x j+s)%q+h<q := by
      by_contra! bd;exact nh (mem_filter.mpr ⟨(mem_powerset.mp sub) jm,bd⟩)
    first | rw [unchanged hq notHit];exact hit j hj | rw [←unchanged hq notHit];exact hit j hj

/-- One can move a matching in either direction between the two phases,
losing at most the occupied sites in the strip where the quotient changes. -/
theorem phase_transfer {q s h k : ℕ} (hq : 0<q) (A : Finset ℕ) (M : Finset (Finset ℕ))
    (dis : (M:Set (Finset ℕ)).Pairwise Disjoint) :
    ∃D⊆M, M.card≤D.card+(strip q s h A).card ∧
      (∀T∈D,T∈witnesses k q s A ↔ T∈witnesses k q (s+h) A) := by
  classical
  let S:=strip q s h A
  let D:=M.filter (fun T=>Disjoint T S)
  have each {T} (ht:T∈M\D) : ∃x∈T,x∈S := by
    obtain ⟨m,nd⟩:=mem_sdiff.mp ht
    by_contra! out
    exact nd (mem_filter.mpr ⟨m,disjoint_left.mpr (fun x hx hs=>out x hx hs)⟩)
  let pick (T : Finset ℕ) := if m:T∈M\D then (each m).choose else 0
  have witness {T} (m:T∈M\D) : pick T∈T ∧ pick T∈S := by
    simp only [pick,dite_eq_left m]
    exact (each m).choose_spec
  have charged : (M\D).card≤S.card := by
    apply card_le_card_of_injOn pick (fun T m=>(witness m).2)
    intro T m U n eq
    by_contra ne
    exact disjoint_left.mp (dis (mem_sdiff.mp m).1 (mem_sdiff.mp n).1 ne)
      (witness m).1 (eq.symm ▸ (witness n).1)
  exact ⟨D,filter_subset ..,by change M.card≤D.card+S.card;have := card_le_card_sdiff_add_card (s:=M) (t:=D);omega,
    fun T ht=>transport hq A T (mem_filter.mp ht).2⟩

private theorem decode {q s h J : ℕ} (hq:0<q) (hh:0<h) (w : 4*h*J≤q)
    {A S : Finset ℕ} (fit:S⊆range J) (cap:APFree 3 S) {x y z i j k : ℕ}
    (hx:x∈strip q s h A) (hy:y∈strip q s h A) (hz:z∈strip q s h A)
    (hi:i∈S) (hj:j∈S) (hk:k∈S)
    (eq : x+2*h*i+(z+2*h*k)=2*(y+2*h*j)) : i=j ∧ j=k := by
  let d (x : ℕ) : ℤ := (((x+s)%q):ℕ)-(q:ℤ)
  let n (x : ℕ) : ℤ := (((x+s)/q):ℕ)+ (1:ℤ)
  have bounds {v} (mem:v∈strip q s h A) : -(h:ℤ)≤d v ∧ d v<0 := by
    have m: q≤(v+s)%q+h := (mem_filter.mp mem).2
    have nm := Nat.mod_lt (v+s) hq
    change -(h:ℤ)≤(((v+s)%q:ℕ):ℤ)-(q:ℤ) ∧ (((v+s)%q:ℕ):ℤ)-(q:ℤ)<0
    omega
  have rep (v : ℕ) : (v:ℤ)+s=q*n v+d v := by
    have e : (v:ℤ)+s=q*((((v+s)/q):ℕ):ℤ)+(((v+s)%q:ℕ):ℤ) := by
      exact_mod_cast (Nat.div_add_mod (v+s) q).symm
    dsimp only [n,d];linear_combination e
  let E : ℤ := (i:ℤ)+k-2*j
  let R : ℤ := d x+d z-2*d y
  let H : ℤ := n x+n z-2*n y
  have b1:=bounds hx;have b2:=bounds hy;have b3:=bounds hz
  have rb : -2*(h:ℤ)<R ∧ R<2*h := by dsimp [R];omega
  have iJ:=mem_range.mp (fit hi);have jJ:=mem_range.mp (fit hj);have kJ:=mem_range.mp (fit hk)
  have eb : -2*((J:ℤ)-1)≤E ∧ E≤2*(J-1:ℤ) := by dsimp [E];omega
  have wr : 4*(h:ℤ)*J≤q := by exact_mod_cast w
  have eqr : (q:ℤ)*H= -(2*h*E+R) := by
    zify at eq;dsimp [E,R,H]
    linear_combination eq-rep x-rep z+2*rep y
  have hpos : (0:ℤ)≤2*h := by omega
  have qpos : (0:ℤ)≤q := by omega
  have a:=mul_le_mul_of_nonneg_left eb.1 hpos
  have b:=mul_le_mul_of_nonneg_left eb.2 hpos
  have zero : H=0 := by
    rcases lt_trichotomy H 0 with v|v|v
    · have f:=mul_le_mul_of_nonneg_left (show H≤ -1 by omega) qpos
      linarith only [f,eqr,b,rb.2,wr,hpos]
    · exact v
    · have f:=mul_le_mul_of_nonneg_left (show 1≤H by omega) qpos
      linarith only [f,eqr,a,rb.1,wr,hpos]
  rw [zero,mul_zero] at eqr
  have zE : E=0 := by
    rcases lt_trichotomy E 0 with v|v|v
    · have f:=mul_le_mul_of_nonneg_left (show E≤ -1 by omega) hpos
      linarith only [f,eqr,rb.2]
    · exact v
    · have f:=mul_le_mul_of_nonneg_left (show 1≤E by omega) hpos
      linarith only [f,eqr,rb.1]
  have m : i+k=2*j := by dsimp [E] at zE;omega
  have first := Erdos142UnitGap.of_free cap _ hi _ hj _ hk m
  exact ⟨first,by omega⟩

/-- The uniform modulus is the reciprocal of an ordinary extremal number
at scale J, where the phase displacement h satisfies 4 h J ≤ q. -/
theorem strip_bound {N q s h J : ℕ} (hq : 0<q) (hh : 0<h) (w : 4*h*J≤q) (A : Finset ℕ)
    (fit : A⊆range N) (cap : APFree 3 A) :
    (strip q s h A).card*r 3 J≤r 3 (N+q) := by
  classical
  obtain ⟨S,rangeS,capS,sizeS⟩ := r_spec (k:=3) (by decide) J
  let B:=strip q s h A
  let Z:=B ×ˢ S
  let val := fun p : ℕ×ℕ =>p.1+2*h*p.2
  have inject : Set.InjOn val Z := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
    obtain ⟨xx,ii⟩:=mem_product.mp hx
    obtain ⟨yy,jj⟩:=mem_product.mp hy
    change x∈B at xx;change y∈B at yy;change i∈S at ii;change j∈S at jj
    change x+2*h*i=y+2*h*j at eq
    have d:=decode hq hh w rangeS capS xx yy xx ii jj ii (by omega)
    exact Prod.ext (by rw [d.1] at eq;omega) d.1
  have good : APFree 3 (Z.image val) := by
    intro a d line
    obtain ⟨x,hx,xe⟩:=mem_image.mp (line 0 (by decide))
    obtain ⟨y,hy,ye⟩:=mem_image.mp (line 1 (by decide))
    obtain ⟨z,hz,ze⟩:=mem_image.mp (line 2 (by decide))
    obtain ⟨xb,xi⟩:=mem_product.mp hx
    obtain ⟨yb,yi⟩:=mem_product.mp hy
    obtain ⟨zb,zi⟩:=mem_product.mp hz
    dsimp [val] at xe ye ze
    have a:=decode hq hh w rangeS capS xb yb zb xi yi zi (by omega)
    rw [a.1] at xe;rw [←a.2] at ze
    have equal:=Erdos142UnitGap.of_free cap _ (mem_filter.mp xb).1 _ (mem_filter.mp yb).1 _
      (mem_filter.mp zb).1 (by omega)
    omega
  have count : (Z.image val).card=B.card*r 3 J := by
    rw [card_image_of_injOn inject,card_product,sizeS]
  rw [←count]
  apply le_r _ good
  intro x hx
  obtain ⟨p,hp,rfl⟩:=mem_image.mp hx
  obtain ⟨b,i⟩:=mem_product.mp hp
  have u:=mem_range.mp (fit (mem_filter.mp b).1)
  have digit:=mem_range.mp (rangeS i)
  have a:=Nat.mul_le_mul_left (2*h) digit.le
  have k : 2*h*J≤4*h*J := Nat.mul_le_mul_right J (by omega)
  dsimp [val];simp only [mem_range];omega

end Erdos142PhaseContinuity
