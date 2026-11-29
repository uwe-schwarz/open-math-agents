import Erdos142CarryPalette

/-! The source mass in an admissible carry band. -/
namespace Erdos142CarryPalette
open Finset Erdos142General
open scoped Classical

private def digits : Finset ℕ := {0,1,3,4}

private theorem rigid_digits : ∀x∈digits,∀y∈digits,∀z∈digits,x+z=2*y → x=y ∧ y=z := by
  decide

private def border (q s w : ℕ) (A : Finset ℕ) :=
  A.filter fun x=>(x+s)%q<w ∨ q-w≤(x+s)%q

private def signedResidue (q s w x : ℕ) : ℤ :=
  if (x+s)%q<w then ((x+s)%q:ℕ) else ((x+s)%q:ℕ)-(q:ℤ)

private theorem residue_rep {q s w : ℕ} (hq : 0<q) {A : Finset ℕ} {x : ℕ}
    (mem : x∈border q s w A) :
    -(w:ℤ)≤signedResidue q s w x ∧ signedResidue q s w x≤w ∧
    ∃ h : ℤ, (x:ℤ)+s=q*h+signedResidue q s w x := by
  have upper := Nat.mod_lt (x+s) hq
  have hit := (mem_filter.mp mem).2
  have ds : (x:ℤ)+s=q*((((x+s)/q):ℕ):ℤ)+(((x+s)%q:ℕ):ℤ) := by
    exact_mod_cast (Nat.div_add_mod (x+s) q).symm
  unfold signedResidue
  split_ifs with pos
  · exact ⟨by omega,by omega,_,ds⟩
  · refine ⟨by omega,by omega,((((x+s)/q):ℕ):ℤ)+1,?_⟩
    linear_combination ds

private lemma decode {q s w : ℕ} (large : 64≤q) (size : 64*w≤q) {A : Finset ℕ}
    {x y z i j k : ℕ} (hx:x∈border q s w A) (hy:y∈border q s w A) (hz:z∈border q s w A)
    (hi:i∈digits) (hj:j∈digits) (hk:k∈digits)
    (eq : x+(4*w+1)*i+(z+(4*w+1)*k)=2*(y+(4*w+1)*j)) : i=j ∧ j=k := by
  obtain ⟨rx,sx,m,dm⟩ := residue_rep (by omega) hx
  obtain ⟨ry,sy,n,dn⟩ := residue_rep (by omega) hy
  obtain ⟨rz,sz,b,db⟩ := residue_rep (by omega) hz
  let E : ℤ := (i:ℤ)+k-2*j
  let D : ℤ := signedResidue q s w x+signedResidue q s w z-2*signedResidue q s w y
  have di (t) (mem : t∈digits) : t≤4 := by simp [digits] at mem; omega
  have i4:=di _ hi; have j4:=di _ hj;have k4:=di _ hk
  have dBound : -(4*(w:ℤ))≤D ∧ D≤4*w := by dsimp [D]; omega
  have eBound : -8≤E ∧ E≤8 := by dsimp [E];omega
  have q0 : (0:ℤ)<q := by omega
  have step0 : (0:ℤ)<4*w+1 := by omega
  have multiple : (q:ℤ)*(m+b-2*n)= -((4*w+1)*E+D) := by
    zify at eq
    dsimp [E,D]
    linear_combination eq-dm-db+2*dn
  have m1 := mul_le_mul_of_nonneg_left eBound.1 step0.le
  have m2 := mul_le_mul_of_nonneg_left eBound.2 step0.le
  have room : 36*(w:ℤ)+8<q := by omega
  have rn : m+b-2*n=0 := by
    rcases lt_trichotomy (m+b-2*n) 0 with h|h|h
    · have small := mul_le_mul_of_nonneg_left (show m+b-2*n≤ -1 by omega) q0.le
      linarith only [small,multiple,m2,dBound.2,room]
    · exact h
    · have big := mul_le_mul_of_nonneg_left (show 1≤m+b-2*n by omega) q0.le
      linarith only [big,multiple,m1,dBound.1,room]
  rw [rn,mul_zero] at multiple
  have e0 : E=0 := by
    rcases lt_trichotomy E 0 with h|h|h
    · have hd := mul_le_mul_of_nonneg_left (show E≤ -1 by omega) step0.le
      linarith only [hd,multiple,dBound.2]
    · exact h
    · have hd := mul_le_mul_of_nonneg_left (show 1≤E by omega) step0.le
      linarith only [hd,multiple,dBound.1]
  exact rigid_digits i hi j hj k hk (by dsimp [E] at e0; omega)

/-- A neighborhood of the residue cut admits four disjoint translated copies
inside a single ordinary cap. -/
theorem border_bound {q s w N : ℕ} (large : 64≤q) (size : 64*w≤q) (A : Finset ℕ)
    (fit : A⊆range N) (cap : APFree 3 A) :
    4*(border q s w A).card≤r 3 (N+q) := by
  let B := border q s w A
  let Z := B ×ˢ digits
  let val := fun p : ℕ×ℕ => p.1+(4*w+1)*p.2
  have inject : Set.InjOn val Z := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
    obtain ⟨xx,ii⟩ := mem_product.mp hx
    obtain ⟨yy,jj⟩ := mem_product.mp hy
    change x∈B at xx;change y∈B at yy;change i∈digits at ii;change j∈digits at jj
    change x+(4*w+1)*i=y+(4*w+1)*j at eq
    have e := decode large size xx yy xx ii jj ii (by omega)
    exact Prod.ext (by rw [e.1] at eq;omega) e.1
  have good : APFree 3 (Z.image val) := by
    intro a d hits
    obtain ⟨p,hp,ep⟩ := mem_image.mp (hits 0 (by decide))
    obtain ⟨u,hu,eu⟩ := mem_image.mp (hits 1 (by decide))
    obtain ⟨v,hv,ev⟩ := mem_image.mp (hits 2 (by decide))
    obtain ⟨pp,i⟩ := mem_product.mp hp
    obtain ⟨uu,j⟩ := mem_product.mp hu
    obtain ⟨vv,k⟩ := mem_product.mp hv
    dsimp [val] at ep eu ev
    have eq := decode large size pp uu vv i j k (by omega)
    rw [eq.1] at ep; rw [←eq.2] at ev
    have same := Erdos142UnitGap.of_free cap _ (mem_filter.mp pp).1 _ (mem_filter.mp uu).1 _
      (mem_filter.mp vv).1 (by omega)
    omega
  have size' : (Z.image val).card=4*B.card := by
    rw [card_image_of_injOn inject,card_product,show digits.card=4 by decide,mul_comm]
  rw [←size']
  apply le_r _ good
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨bb,ii⟩ := mem_product.mp hp
  have edge:=mem_range.mp (fit (mem_filter.mp bb).1)
  have ub : p.2≤4 := by simp [digits] at ii;omega
  have four := Nat.mul_le_mul_left (4*w+1) ub
  dsimp [val];simp only [mem_range];omega

private lemma heaviest (A : Finset ℕ) (f : ℕ→ℕ) (bound : ∀ x∈A,f x<128) :
    ∃ j<128, A.card≤128*(A.filter (fun x=>f x=j)).card := by
  classical
  let bins (j : ℕ) := A.filter (fun x=>f x=j)
  obtain ⟨j,hj,top⟩ := (range 128).exists_max_image (fun j=>(bins j).card) (by simp)
  refine ⟨j,mem_range.mp hj,?_⟩
  have cover : A⊆(range 128).biUnion bins := fun x hx=>mem_biUnion.mpr
    ⟨f x,mem_range.mpr (bound x hx),mem_filter.mpr ⟨hx,rfl⟩⟩
  have count := (card_le_card cover).trans card_biUnion_le
  have sum := sum_le_sum (s:=range 128) (fun i hi=>top i hi)
  exact count.trans (by simpa [bins] using sum)

private lemma singleton {q s N : ℕ} (hq : 0<q) (small : q≤128)
    (A : Finset ℕ) (_fit : A⊆range N) :
    ∃l u, Admissible q l u ∧ A.card≤128*(bandPoints q s l u A).card := by
  obtain ⟨j,_,bound⟩ := heaviest A (fun x=>(x+s)%q) (fun x _=>(Nat.mod_lt _ hq).trans_le small)
  by_cases jq : j<q
  · refine ⟨j,j,⟨by omega,jq,by omega,by omega⟩,?_⟩
    have sub : A.filter (fun x=>(x+s)%q=j)⊆bandPoints q s j j A := by
      intro x hx
      obtain ⟨hit,eq⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hit,by omega,by omega⟩
    exact bound.trans (Nat.mul_le_mul_left 128 (card_le_card sub))
  · have zero : A.filter (fun x=>(x+s)%q=j)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have eq := (mem_filter.mp hx).2
      have := Nat.mod_lt (x+s) hq
      omega
    rw [zero,card_empty,mul_zero] at bound
    exact ⟨0,0,⟨by omega,hq,by omega,by omega⟩,by omega⟩

/-- A set with few cut-residue points has appreciable mass in one of at most
128 admissible residue bands, for every phase and every radix. -/
theorem common_band {q s N : ℕ} (hq : 0<q) (A : Finset ℕ) (fit : A⊆range N)
    (cap : APFree 3 A) : ∃ l u, Admissible q l u ∧
      4*A.card≤512*(bandPoints q s l u A).card+r 3 (N+q) := by
  classical
  by_cases sq : q≤128
  · obtain ⟨l,u,band,bound⟩ := singleton (s:=s) hq sq A fit
    exact ⟨l,u,band,by omega⟩
  let w := q/64
  have pos : 0<w := by dsimp [w];omega
  have ub : 64*w≤q := by dsimp [w];omega
  have ratio : q<128*w := by dsimp [w];omega
  let B := border q s w A
  let D := A\B
  let f (x : ℕ) := ((x+s)%q)/w
  have labels (x) (_ : x∈D) : f x<128 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    exact (Nat.mod_lt (x+s) hq).trans ratio
  obtain ⟨j,_,bound⟩ := heaviest D f labels
  let U := D.filter (fun x=>f x=j)
  have bd := border_bound (s:=s) (by omega : 64≤q) ub A fit cap
  change 4*B.card≤_ at bd
  have cost : A.card≤D.card+B.card := card_le_card_sdiff_add_card
  by_cases ne : U.Nonempty
  · let l := j*w
    let u := min (l+w-1) (q-w-1)
    have hit {x} (hx:x∈U) : x∈A ∧ l≤(x+s)%q ∧ (x+s)%q≤u ∧ w≤l := by
      obtain ⟨hD,eq⟩ := mem_filter.mp hx
      obtain ⟨aa,nb⟩ := mem_sdiff.mp hD
      have clear : w≤(x+s)%q ∧ (x+s)%q<q-w := by
        have outside : ¬((x+s)%q<w ∨ q-w≤(x+s)%q) := fun bad=>nb (mem_filter.mpr ⟨aa,bad⟩)
        omega
      have ej : (x+s)%q/w=j := eq
      have lower := Nat.mul_div_le ((x+s)%q) w
      rw [ej,mul_comm] at lower
      have upper : (x+s)%q<(j+1)*w := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
      have nj : 0<j := by
        by_contra! z
        have zero : j=0 := by omega
        rw [zero] at upper;omega
      refine ⟨aa,lower,?_,?_⟩
      · dsimp [u,l]; rw [Nat.add_mul,one_mul] at upper; omega
      · exact le_mul_of_one_le_left' (by omega : 1≤j)
    obtain ⟨x,hx⟩ := ne
    obtain ⟨_,lo,hi,wl⟩ := hit hx
    have constraints : Admissible q l u := by
      unfold Admissible;dsimp [u] at *;omega
    have subs : U⊆bandPoints q s l u A := by
      intro y hy;exact mem_filter.mpr ⟨(hit hy).1,(hit hy).2.1,(hit hy).2.2.1⟩
    have more := card_le_card subs
    change D.card≤128*U.card at bound
    exact ⟨l,u,constraints,by omega⟩
  · have z : U=∅ := not_nonempty_iff_eq_empty.mp ne
    change D.card≤128*U.card at bound
    rw [z,card_empty,mul_zero] at bound
    exact ⟨0,0,⟨by omega,hq,by omega,by omega⟩,by omega⟩

/-- Unconditional two-radix matching inequality at each individual phase of
every interval cap. -/
theorem two_radices {q s N : ℕ} (hq : 0<q) (A : Finset ℕ) (fit : A⊆range N)
    (cap : APFree 3 A) :
    ∃M⊆Erdos142InsertedDigit.witnesses 3 q s A ∪ Erdos142InsertedDigit.witnesses 3 (2*q) s A,
      (M:Set (Finset ℕ)).Pairwise Disjoint ∧ 1028*A.card≤1025*r 3 (N+q)+4608*M.card := by
  obtain ⟨l,u,band,size⟩ := common_band (s:=s) hq A fit cap
  obtain ⟨M,sub,dis,gain⟩ := band_packing (s:=s) hq band A fit cap
  exact ⟨M,sub,dis,by omega⟩

end Erdos142CarryPalette
