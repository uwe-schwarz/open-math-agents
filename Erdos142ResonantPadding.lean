import Erdos142PeriodicDensity
import Mathlib.Data.Nat.Dist
import Erdos142SubThreshold

/-! # Bounded-step periodic padding at the critical interval length

At period kD the step D cycles through a whole residue class modulo D.
Therefore casting an interval cap to that period cannot create an arithmetic
progression of step D. A gap of D−1 suffices for all the smaller steps.
-/

namespace Erdos142ResonantPadding
open Finset Erdos142General Erdos142General.Periodic

/-- Every residue class modulo D in the period kD has exactly the expected
ordinary representatives, and a k-term orbit of step D visits all of them. -/
private theorem row {k D : ℕ} (hk : 0<k) (hD : 0<D)
    (a : ZMod (k*D)) (j : ℕ) (hj : j<k) :
    ∃ i<k, (a+((i*D:ℕ):ZMod (k*D))).val=a.val%D+j*D := by
  let _ : NeZero (k*D) := ⟨(Nat.mul_pos hk hD).ne'⟩
  let h := a.val/D
  let b := a.val%D
  have small : b<D := Nat.mod_lt _ hD
  have row_fit : b+j*D<k*D := calc
    b+j*D < (j+1)*D := by rw [Nat.succ_mul]; omega
    _ ≤ k*D := Nat.mul_le_mul_right D hj
  have hfit : h<k := (Nat.div_lt_iff_lt_mul hD).mpr (ZMod.val_lt a)
  have av : b+h*D=a.val := Nat.mod_add_div' _ _
  have reduce (i t : ℕ) (eq : h+i=j+t*k) :
      (a+((i*D:ℕ):ZMod (k*D))).val=b+j*D := by
    have add : a.val+i*D=b+j*D+t*(k*D) := calc
      a.val+i*D = b+(h+i)*D := by rw [←av]; ring
      _ = b+j*D+t*(k*D) := by rw [eq]; ring
    rw [←ZMod.natCast_zmod_val a,←Nat.cast_add,add,Nat.cast_add,Nat.cast_mul,
      ZMod.natCast_self,mul_zero,add_zero,ZMod.val_natCast_of_lt row_fit]
  by_cases hle : h≤j
  · exact ⟨j-h,(Nat.sub_le _ _).trans_lt hj,reduce _ 0 (by omega)⟩
  · exact ⟨k+j-h,by omega,reduce _ 1 (by omega)⟩

/-- A cap on the critical interval packs directly into the period kD. -/
theorem pack {k D : ℕ} (hk : 2≤k) (hD : 0<D) {A : Finset ℕ}
    (fit : A⊆range ((k-1)*D+1)) (free : APFree k A) :
    ∃ C : Finset (ZMod (k*D)), CyclicFree k D (k*D) C ∧ C.card=A.card := by
  have hk0 : 0<k := by omega
  let _ : NeZero (k*D) := ⟨(Nat.mul_pos hk0 hD).ne'⟩
  have kd : k*D=(k-1)*D+D := by
    conv_lhs => rw [show k=(k-1)+1 by omega,Nat.succ_mul]
  have site {x : ℕ} (hx : x∈A) : x<k*D := by
    have := mem_range.mp (fit hx)
    omega
  let C := A.image (fun i : ℕ => (i:ZMod (k*D)))
  have repr {c : ZMod (k*D)} (hc : c∈C) : c.val∈A := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    rwa [ZMod.val_natCast_of_lt (site hx)]
  have inject : Set.InjOn (fun x : ℕ => (x:ZMod (k*D))) (A : Set ℕ) := by
    intro x hx y hy eq
    have vals := congrArg ZMod.val eq
    simpa only [ZMod.val_natCast_of_lt (site hx),ZMod.val_natCast_of_lt (site hy)] using vals
  refine ⟨C,?_,card_image_of_injOn inject⟩
  intro a d ds terms
  by_cases eq : d=D
  · subst d
    apply free (a.val%D) D
    intro j hj
    obtain ⟨i,hi,hit⟩ := row hk0 hD a j hj
    rw [←hit]
    exact repr (terms i hi)
  · have small := lt_of_le_of_ne ds eq
    have nowrap (j : ℕ) (hj : j<k) : (a+((j*d:ℕ):ZMod (k*D))).val=a.val+j*d := by
      induction j with
      | zero => simp
      | succ j ih =>
        let b : ZMod (k*D) := a+((j*d:ℕ):ZMod (k*D))
        have top : b.val<(k-1)*D+1 := mem_range.mp (fit (repr (terms j (by omega))))
        have hmod : a+(((j+1)*d:ℕ):ZMod (k*D))=((b.val+d:ℕ):ZMod (k*D)) := by
          simp only [Nat.add_mul,one_mul,Nat.cast_add,ZMod.natCast_zmod_val,b,add_assoc]
        rw [hmod,ZMod.val_natCast_of_lt (show b.val+d<k*D by omega)]
        change (a+((j*d:ℕ):ZMod (k*D))).val+d=_
        rw [ih (by omega),Nat.succ_mul,Nat.add_assoc]
    apply free a.val d
    intro j hj
    rw [←nowrap j hj]
    exact repr (terms j hj)

/-- At the critical interval, identity padding saves one site in every period. -/
theorem lower {k D : ℕ} (hk : 2≤k) (hD : 0<D) :
    (r k ((k-1)*D+1):ℝ)/(k*D:ℕ)≤rho k D := by
  have hp : 0<k*D := Nat.mul_pos (by omega) hD
  obtain ⟨A,fit,free,card⟩ := r_spec (k:=k) (by omega) ((k-1)*D+1)
  obtain ⟨C,hC,cC⟩ := pack hk hD fit free
  unfold rho
  apply le_csSup
  · use 1
    rintro x ⟨p,pp,B,_,rfl⟩
    let _ : NeZero p := ⟨pp.ne'⟩
    apply (div_le_one (by exact_mod_cast pp)).mpr
    exact_mod_cast (by simpa only [ZMod.card] using B.card_le_univ : B.card≤p)
  · exact ⟨k*D,hp,C,hC,by rw [cC,card]⟩

/-- Both interior sites that could complete a crossing triple have empty
neighborhoods. The distances are measured from the two ends of [0,m). -/
def Clear (m D s : ℕ) (A : Finset ℕ) : Prop :=
  ∀x∈A, s<Nat.dist x D ∧ s<Nat.dist (m-1-x) D

private theorem join {k m D g : ℕ} (hk : 3≤k) (A R : Finset ℕ)
    (fit : A⊆range m) (fitR : R⊆range m) (free : APFree k A) (freeR : APFree k R)
    (leftSafe : ∀x d, d≤D → x∈A → x+d∈A → m+g≤x+2*d → False)
    (rightSafe : ∀x d, d≤D → x∈A → m+g≤x+d → x+2*d-(m+g)∈R → False) :
    ∃B : Finset ℕ, B⊆range (2*m+g) ∧ LocalFree k D B ∧ B.card=A.card+R.card := by
  classical
  let c := m+g
  let B := A ∪ R.image (c+·)
  have site {x : ℕ} (hx : x∈A) := mem_range.mp (fit hx)
  have siteR {x : ℕ} (hx : x∈R) := mem_range.mp (fitR hx)
  have mc : m≤c := by dsimp [c]; omega
  have region {x : ℕ} (hx : x∈B) : x∈A ∨ ∃b∈R, c+b=x := by
    rcases mem_union.mp hx with h | h
    · exact Or.inl h
    · exact Or.inr (mem_image.mp h)
  have left {x : ℕ} (hx : x∈B) (lo : x<c) : x∈A := by
    rcases region hx with h | ⟨b,_,he⟩
    · exact h
    · omega
  have right {x : ℕ} (hx : x∈B) (hi : c≤x) : x-c∈R := by
    rcases region hx with h | ⟨b,hb,he⟩
    · have := site h; omega
    · simpa [←he] using hb
  refine ⟨B,?_,?_,?_⟩
  · intro x hx
    rw [mem_range]
    rcases region hx with h | ⟨b,hb,he⟩
    · have := site h; omega
    · have := siteR hb
      dsimp [c] at he
      omega
  · intro a d ds terms
    by_cases start : c≤a
    · apply freeR (a-c) d
      intro j hj
      have h := right (terms j hj) (by omega : c≤a+j*d)
      rwa [show a+j*d-c=a-c+j*d by omega] at h
    by_cases endpt : a+(k-1)*d<c
    · apply free a d
      intro j hj
      have := Nat.mul_le_mul_right d (show j≤k-1 by omega)
      exact left (terms j hj) (by omega)
    have crossing : ∃ j : ℕ, c≤a+j*d := ⟨k-1,by omega⟩
    let u := Nat.find crossing
    have ur : c≤a+u*d := Nat.find_spec crossing
    have ul (j : ℕ) (ju : j<u) : a+j*d<c := by
      exact lt_of_not_ge (Nat.find_min crossing ju)
    have uk : u≤k-1 := Nat.find_min' crossing (show c≤a+(k-1)*d by omega)
    have up : 0<u := by
      by_contra! hz
      have ue : u=0 := by omega
      rw [ue,Nat.zero_mul,Nat.add_zero] at ur
      omega
    by_cases two : 2≤u
    · obtain ⟨v,hv⟩ : ∃v, u=v+2 := ⟨u-2,by omega⟩
      have a0 := left (terms v (by omega)) (ul v (by omega))
      have a1 := left (terms (v+1) (by omega)) (ul (v+1) (by omega))
      rw [hv] at ur
      simp only [Nat.succ_mul] at a1 ur
      exact False.elim (leftSafe _ d ds a0 (by simpa [Nat.add_assoc] using a1)
        (by dsimp [c] at ur; omega))
    · have one : u=1 := by omega
      rw [one,Nat.one_mul] at ur
      have a0 : a∈A := left (by simpa using terms 0 (by omega)) (by omega)
      have a2 := right (terms 2 (by omega)) (show c≤a+2*d by omega)
      exact False.elim (rightSafe _ d ds a0 ur a2)
  · have dis : Disjoint A (R.image (c+·)) := by
      rw [Finset.disjoint_left]
      intro x hx mem
      obtain ⟨b,_,he⟩ := mem_image.mp mem
      have := site hx
      omega
    rw [show B=A ∪ R.image (c+·) by rfl,card_union_of_disjoint dis,
      card_image_of_injective _ (add_right_injective c)]

/-- Two interval caps separated by D−s empty sites form a bounded-step word
when the companion neighborhoods are empty. -/
theorem seam {k m D s : ℕ} (hk : 3≤k) (hs : s≤D) (A : Finset ℕ)
    (fit : A⊆range m) (free : APFree k A) (safe : Clear m D s A) :
    ∃ B : Finset ℕ, B⊆range (2*m+(D-s)) ∧ LocalFree k D B ∧ B.card=2*A.card := by
  rw [show 2*A.card=A.card+A.card by omega]
  apply join hk A A fit fit free free
  · intro x d hd mem next cross
    have loc := (safe x mem).2
    have cap := mem_range.mp (fit next)
    unfold Nat.dist at loc
    omega
  · intro x d hd mem cross next
    have loc := (safe _ next).1
    have cap := mem_range.mp (fit mem)
    unfold Nat.dist at loc
    omega

/-- Every other seam can use the shorter gap. -/
theorem guard_saving {k m D s : ℕ} (hk : 3≤k) (hm : 0<m) (hs : s≤D) (A : Finset ℕ)
    (fit : A⊆range m) (free : APFree k A) (safe : Clear m D s A) :
    (2*A.card:ℝ)/(2*m+(D-s)+D:ℕ)≤rho k D := by
  obtain ⟨B,bfit,localFree,count⟩ := seam hk hs A fit free safe
  obtain ⟨C,periodic,cC⟩ := repeat_word (by omega : 0<2*m+(D-s)+D) bfit localFree
  unfold rho
  apply le_csSup
  · use 1
    rintro x ⟨p,pp,V,_,rfl⟩
    let _ : NeZero p := ⟨pp.ne'⟩
    apply (div_le_one (by exact_mod_cast pp)).mpr
    exact_mod_cast (by simpa only [ZMod.card] using V.card_le_univ : V.card≤p)
  · exact ⟨_,by omega,C,periodic,by rw [cC,count]; push_cast; rfl⟩

/-- When the original block is at least twice the saved width, every seam
can be shortened. Two consecutive steps cannot cross two seams. -/
theorem all_seams {k m D s : ℕ} (hk : 3≤k) (hm : 0<m) (hs : s≤D) (room : 2*s≤m)
    (A : Finset ℕ) (fit : A⊆range m) (free : APFree k A) (safe : Clear m D s A) :
    (A.card:ℝ)/(m+(D-s):ℕ)≤rho k D := by
  classical
  let p := m+(D-s)
  have pp : 0<p := by dsimp [p]; omega
  let _ : NeZero p := ⟨pp.ne'⟩
  have bound {x : ℕ} (hx : x∈A) : x<p := by have := mem_range.mp (fit hx); dsimp [p]; omega
  let C := A.image (fun i : ℕ => (i:ZMod p))
  have repr {c : ZMod p} (hc : c∈C) : c.val∈A := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    rwa [ZMod.val_natCast_of_lt (bound hx)]
  have inject : Set.InjOn (fun x : ℕ => (x:ZMod p)) (A:Set ℕ) := by
    intro x hx y hy eq
    have vals := congrArg ZMod.val eq
    simpa only [ZMod.val_natCast_of_lt (bound hx),ZMod.val_natCast_of_lt (bound hy)] using vals
  have cyclic : CyclicFree k D p C := by
    intro a d ds terms
    have mem (j : ℕ) (hj : j<k) : (a.val+j*d)%p∈A := by
      have h := repr (terms j hj)
      rwa [←ZMod.natCast_zmod_val a,←Nat.cast_add,ZMod.val_natCast] at h
    have left (j : ℕ) (hj : j<k) (low : a.val+j*d<p) : a.val+j*d∈A := by
      simpa only [Nat.mod_eq_of_lt low] using mem j hj
    by_cases endpt : a.val+(k-1)*d<p
    · apply free a.val d
      intro j hj
      have := Nat.mul_le_mul_right d (show j≤k-1 by omega)
      exact left j hj (by omega)
    have crossing : ∃j : ℕ, p≤a.val+j*d := ⟨k-1,by omega⟩
    let u := Nat.find crossing
    have ur : p≤a.val+u*d := Nat.find_spec crossing
    have ul (j : ℕ) (ju : j<u) : a.val+j*d<p := lt_of_not_ge (Nat.find_min crossing ju)
    have uk : u≤k-1 := Nat.find_min' crossing (show p≤a.val+(k-1)*d by omega)
    have av : a.val∈A := by simpa using repr (terms 0 (by omega))
    have am := mem_range.mp (fit av)
    have up : 0<u := by
      by_contra! hz
      have ue : u=0 := by omega
      rw [ue,Nat.zero_mul,Nat.add_zero] at ur
      exact (not_lt.mpr ur) (bound av)
    by_cases two : 2≤u
    · obtain ⟨v,hv⟩ : ∃v, u=v+2 := ⟨u-2,by omega⟩
      have a0 := left v (by omega) (ul v (by omega))
      have a1 := left (v+1) (by omega) (ul (v+1) (by omega))
      have loc := (safe _ a0).2
      have lim := mem_range.mp (fit a1)
      rw [hv] at ur
      simp only [Nat.add_mul,Nat.one_mul,Nat.two_mul] at lim ur
      dsimp [p] at ur
      unfold Nat.dist at loc
      omega
    · have one : u=1 := by omega
      rw [one,Nat.one_mul] at ur
      have once : (a.val+2*d)%p=a.val+2*d-p := by
        rw [Nat.mod_eq_sub_mod (by omega : p≤a.val+2*d),Nat.mod_eq_of_lt]
        dsimp [p]
        omega
      have a2 := mem 2 (by omega)
      rw [once] at a2
      have loc := (safe _ a2).1
      dsimp [p] at loc ur
      unfold Nat.dist at loc
      omega
  unfold rho
  apply le_csSup
  · use 1
    rintro x ⟨b,bp,V,_,rfl⟩
    let _ : NeZero b := ⟨bp.ne'⟩
    apply (div_le_one (by exact_mod_cast bp)).mpr
    exact_mod_cast (by simpa only [ZMod.card] using V.card_le_univ : V.card≤b)
  · exact ⟨p,pp,C,cyclic,by rw [show C.card=A.card from card_image_of_injOn inject]⟩

/-- Exact equality at a supporting cutoff forces the cutoff itself to be a
site in each nonempty supporting cap. Reflecting the cap makes its left
face serve on both sides of the shorter seam. -/
theorem tight_site {k m D : ℕ} (hk : 3≤k) (hp : 0<D) (A : Finset ℕ)
    (fit : A⊆range m) (free : APFree k A) (nonempty : A.Nonempty)
    (tight : rho k D≤(A.card:ℝ)/((m:ℝ)+D)) : D∈A := by
  classical
  by_contra missing
  let R := A.image (fun x => m-1-x)
  have old {x : ℕ} (hx : x∈A) : x<m := mem_range.mp (fit hx)
  have mp : 0<m := by obtain ⟨x,hx⟩ := nonempty; have := old hx; omega
  have flipped {x : ℕ} (hx : x∈R) : x<m ∧ m-1-x∈A := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := old hy
    exact ⟨by omega,by rwa [show m-1-(m-1-y)=y by omega]⟩
  have fR : APFree k R := by
    intro a d terms
    have stop := (flipped (terms (k-1) (by omega))).1
    apply free (m-1-(a+(k-1)*d)) d
    intro j hj
    have hx := (flipped (terms (k-1-j) (by omega))).2
    have eq : (k-1-j)*d+j*d=(k-1)*d := by rw [←Nat.add_mul,show k-1-j+j=k-1 by omega]
    rwa [show m-1-(a+(k-1)*d)+j*d=m-1-(a+(k-1-j)*d) by omega]
  have inject : Set.InjOn (fun x : ℕ => m-1-x) (A:Set ℕ) := by
    intro x hx y hy eq
    have xl := old hx
    have yl := old hy
    change m-1-x=m-1-y at eq
    omega
  have card : R.card=A.card := card_image_of_injOn inject
  obtain ⟨B,bfit,bfree,sz⟩ := join (D:=D) (g:=D-1) hk R A
    (fun _ hx => mem_range.mpr (flipped hx).1) fit fR free (by
      intro x d ds hx hnext hcross
      have fromEdge := (flipped hx).2
      have endpt := (flipped hnext).1
      exact missing (by rwa [show m-1-x=D by omega] at fromEdge)) (by
      intro x d ds hx hcross follow
      have endpt := (flipped hx).1
      exact missing (by rwa [show x+2*d-(m+(D-1))=D by omega] at follow))
  let P := 2*m+(D-1)+D
  have pp : 0<P := by dsimp [P]; omega
  obtain ⟨C,cFree,szC⟩ := repeat_word pp bfit bfree
  have lower : (C.card:ℝ)/P≤rho k D := by
    unfold rho
    apply le_csSup
    · use 1
      rintro z ⟨p,pp,V,_,rfl⟩
      let _ : NeZero p := ⟨pp.ne'⟩
      apply (div_le_one (by exact_mod_cast pp)).mpr
      exact_mod_cast (by simpa only [ZMod.card] using V.card_le_univ : V.card≤p)
    · exact ⟨P,pp,C,cFree,rfl⟩
  have cross := (div_le_div_iff₀ (by exact_mod_cast pp) (by positivity : 0<(m:ℝ)+D)).mp
    (lower.trans tight)
  rw [szC,sz,card] at cross
  have plen : P+1=2*(m+D) := by dsimp [P]; omega
  have plent : (P:ℝ)+1=2*((m:ℝ)+D) := by exact_mod_cast plen
  push_cast at cross
  nlinarith only [cross,congrArg (·*(A.card:ℝ)) plent,
    (show 0<(A.card:ℝ) by exact_mod_cast nonempty.card_pos)]

/-- A support attaining the identity-padding lower bound nearly forces
occupied sites in its two interior completion neighborhoods. -/
theorem strip_cost {k m D s : ℕ} (hk : 3≤k) (hm : 0<m) (hs : s≤D) (A : Finset ℕ)
    (fit : A⊆range m) (free : APFree k A) (ε : ℝ)
    (supporting : ((m:ℝ)+D)*rho k D≤(1+ε)*A.card) :
    (s:ℝ)*rho k D-2*ε*A.card ≤
      2*((A.filter (fun x => Nat.dist x D≤s ∨ Nat.dist (m-1-x) D≤s)).card:ℝ) := by
  classical
  let E := A.filter (fun x => Nat.dist x D≤s ∨ Nat.dist (m-1-x) D≤s)
  let V := A \ E
  have sfit : V⊆A := sdiff_subset
  have good : Clear m D s V := by
    intro x hx
    obtain ⟨xa,nE⟩ := mem_sdiff.mp hx
    change x∉A.filter _ at nE
    simpa only [mem_filter,xa,true_and,not_or,not_le] using nE
  have lower := guard_saving hk hm hs V (sfit.trans fit)
    (fun a d h => free a d (fun i hi => sfit (h i hi))) good
  have card : V.card+E.card=A.card := card_sdiff_add_card_eq_card (filter_subset ..)
  have cv : (V.card:ℝ)+E.card=A.card := by exact_mod_cast card
  have denom : (0:ℝ)<(2*m+(D-s)+D:ℕ) := by exact_mod_cast (show 0<2*m+(D-s)+D by omega)
  have bulk := (div_le_iff₀ denom).mp lower
  push_cast [Nat.cast_sub hs] at bulk
  change _≤2*(E.card:ℝ)
  nlinarith only [bulk,supporting,cv]

private theorem slice_bound {k : ℕ} {A U : Finset ℕ} (free : APFree k A) (sub : U⊆A)
    (b L : ℕ) (fit : ∀x∈U, b≤x ∧ x<b+L) : U.card≤r k L := by
  have inj : Set.InjOn (fun x : ℕ => x-b) (U:Set ℕ) := by
    intro x hx y hy eq
    have p := (fit x hx).1
    have q := (fit y hy).1
    change x-b=y-b at eq
    omega
  rw [←card_image_of_injOn inj]
  apply le_r
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have := fit x hx
    exact mem_range.mpr (by omega)
  · intro a d h
    apply free (b+a) d
    intro j hj
    obtain ⟨x,hx,eq⟩ := mem_image.mp (h j hj)
    have p := (fit x hx).1
    have e : b+a+j*d=x := by omega
    rw [e]
    exact sub hx

open scoped Classical in
/-- For a single trial cap, the positive cutoffs where identity padding
attains the optimal periodic density have no k-term arithmetic progression.
Their cardinality in a window is bounded by the unrestricted window maximum. -/
theorem tight_window {k m lo : ℕ} (hk : 3≤k) (hp : 0<lo) (H : ℕ)
    (A : Finset ℕ) (fit : A⊆range m) (free : APFree k A) (nonempty : A.Nonempty) :
    let E := (Ico lo (lo+H)).filter (fun D => rho k D≤(A.card:ℝ)/((m:ℝ)+D))
    E⊆A ∧ APFree k E ∧ E.card≤r k H := by
  classical
  intro E
  have sub : E⊆A := by
    intro x hx
    obtain ⟨whereX,equal⟩ := mem_filter.mp hx
    exact tight_site hk (hp.trans_le (mem_Ico.mp whereX).1) A fit free nonempty equal
  exact ⟨sub,fun a d h => free a d (fun j hj => sub (h j hj)),
    slice_bound free sub lo H (fun _ hx => mem_Ico.mp (mem_filter.mp hx).1)⟩

open scoped Classical in
/-- In any interval of H consecutive cutoffs, the number whose completion
neighborhoods meet the cap is bounded using only the unrestricted extremal
number at H+2s. The bound is uniform in m, A and the location of the interval. -/
theorem bad_cutoffs {k m : ℕ} (A : Finset ℕ) (fit : A⊆range m) (free : APFree k A)
    (lo H s : ℕ) :
    ((Ico lo (lo+H)).filter (fun D => ¬Clear m D s A)).card ≤
      2*(2*s+1)*r k (H+2*s) := by
  classical
  let L := A.filter (fun x => lo≤x+s ∧ x<lo+H+s)
  let R := A.filter (fun x => lo≤(m-1-x)+s ∧ m-1-x<lo+H+s)
  let band := fun b : ℕ => Icc (b-s) (b+s)
  have base (b : ℕ) : (band b).card≤2*s+1 := by simp only [band,Nat.card_Icc]; omega
  have lc : L.card≤r k (H+2*s) := by
    apply slice_bound free (filter_subset ..) (lo-s)
    intro x hx
    have h := (mem_filter.mp hx).2
    omega
  have rc : R.card≤r k (H+2*s) := by
    apply slice_bound free (filter_subset ..) (m-(lo+H+s))
    intro x hx
    obtain ⟨xa,h₁,h₂⟩ := mem_filter.mp hx
    have := mem_range.mp (fit xa)
    omega
  let bad := (Ico lo (lo+H)).filter (fun D => ¬Clear m D s A)
  have cover : bad ⊆ L.biUnion band ∪ R.biUnion (fun x => band (m-1-x)) := by
    intro D hD
    obtain ⟨whereD,failed⟩ := mem_filter.mp hD
    obtain ⟨dlo,dhi⟩ := mem_Ico.mp whereD
    unfold Clear at failed
    push Not at failed
    obtain ⟨x,xa,far⟩ := failed
    by_cases close : Nat.dist x D≤s
    · unfold Nat.dist at close
      exact mem_union_left _ (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨xa,by omega⟩,mem_Icc.mpr (by omega)⟩)
    · have alt := far (by omega : s<Nat.dist x D)
      unfold Nat.dist at alt
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨xa,by omega⟩,mem_Icc.mpr (by omega)⟩)
  have account (V : Finset ℕ) (f : ℕ→ℕ) :
      (V.biUnion (fun x => band (f x))).card≤(2*s+1)*V.card := by
    exact card_biUnion_le.trans ((sum_le_sum (fun x _ => base (f x))).trans_eq (by simp [Nat.mul_comm]))
  calc
    bad.card ≤ _ := card_le_card cover
    _ ≤ _ := card_union_le ..
    _ ≤ (2*s+1)*L.card+(2*s+1)*R.card := Nat.add_le_add (account L id) (account R (fun x => m-1-x))
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left (2*s+1) lc,Nat.mul_le_mul_left (2*s+1) rc]

/-- A finite seven-site check suffices to compare all unrestricted identity
paddings at cutoff 2 with a bounded-step word of period 3. -/
private def small (n : ℕ) : ℕ :=
  ((range n).powerset.filter (fun S => ∀a∈range n, ∀d∈Ico 1 n,
    ¬(a∈S ∧ a+d∈S ∧ a+2*d∈S))).sup Finset.card

private theorem le_small (n : ℕ) : r 3 n≤small n := by
  obtain ⟨S,fit,free,card⟩ := r_spec (k:=3) (by decide) n
  rw [←card]
  apply le_sup (f:=Finset.card)
  refine mem_filter.mpr ⟨mem_powerset.mpr fit,?_⟩
  intro a _ d dmem h
  have hd := free a d (by
    intro j hj
    interval_cases j <;> simp_all)
  have := (mem_Ico.mp dmem).1
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem seven : (∀j∈range 7, 7*small j≤4*(j+2)) ∧ small 7≤4 := by decide +kernel

/-- The most density attainable by identity-padding a genuine interval cap
with two zero sites is 4/7. This proves the upper inequality at every length. -/
theorem padding_two (n : ℕ) : 7*r 3 n≤4*(n+2) := by
  let q := n/7
  let j := n%7
  have split : q*7+j=n := Nat.div_add_mod' _ _
  have modlt : j<7 := Nat.mod_lt _ (by decide)
  have block := (le_small 7).trans seven.2
  have tail := (Nat.mul_le_mul_left 7 (le_small j)).trans (seven.1 j (mem_range.mpr modlt))
  have add := r_add_le 3 (q*7) j (by decide)
  rw [split] at add
  have qs := (Erdos142SubThreshold.multiples (k:=3) (by decide) q 7).trans
    (Nat.mul_le_mul_left q block)
  omega

/-- Repetition of 110 has no three-term progression of step 1 or 2. -/
theorem word_two : (2:ℝ)/3≤rho 3 2 := by
  let V : Finset (ZMod 3) := {0,1}
  have free : CyclicFree 3 2 3 V := by
    intro a d h terms
    have check : ∀b : ZMod 3, ∀e : Fin 3,
        (∀j : Fin 3, b+((j.val*e.val : ℕ):ZMod 3)∈({0,1}:Finset (ZMod 3))) → e.val=0 := by
      decide +kernel
    exact check a ⟨d,by omega⟩ (fun j => terms j j.isLt)
  unfold rho
  apply le_csSup
  · use 1
    rintro x ⟨p,pp,V,_,rfl⟩
    let _ : NeZero p := ⟨pp.ne'⟩
    apply (div_le_one (by exact_mod_cast pp)).mpr
    exact_mod_cast (by simpa only [ZMod.card] using V.card_le_univ : V.card≤p)
  · exact ⟨3,by decide,V,free,by norm_num [V]⟩

end Erdos142ResonantPadding
