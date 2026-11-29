import Erdos142InsertedDigit
import Erdos142UnitGap

/-! Compatible insertion witnesses at either of two successive radices. -/

namespace Erdos142CarryPalette
open Finset Erdos142General Erdos142DefectPatterns Erdos142InsertedDigit
open scoped Classical

/-- A boundary-inclusive residue band on which either color is available. -/
def Admissible (q l u : ℕ) : Prop := l≤u ∧ u<q ∧ u≤2*l ∧ 2*u<q+l

def color (q s l u t Y : ℕ) (e : Fin 2) : Prop :=
  (e.val=0 → l≤(Y+s)%q) ∧ (e.val=1 → (Y+s)%q≤u) ∧
  ((Y+s)/q%2=0 → (e.val=1 ↔ (Y+s)%q<t))

def diff (v : Fin 3→ℤ) := v 0+v 2-2*v 1

private lemma bit_word (b : ℤ) (lo : -2≤b) (hi : b≤2) :
    ∃ e : Fin 3→Fin 2, diff (fun i => (e i).val)=b := by
  interval_cases b
  · exact ⟨![0,1,0],by decide⟩
  · exact ⟨![1,1,0],by decide⟩
  · exact ⟨![0,0,0],by decide⟩
  · exact ⟨![1,0,0],by decide⟩
  · exact ⟨![1,0,1],by decide⟩

private lemma diff_bounds {q : ℤ} (_hq : 0<q) (v : Fin 3→ℤ) (bd : ∀ i, 0≤v i ∧ v i<q) :
    -(2*q)<diff v ∧ diff v<2*q := by
  have := bd 0; have := bd 1; have := bd 2
  unfold diff; omega

lemma compatible {Q : ℕ} (_hQ : 0<Q) (s : ℕ) (X : Fin 3→ℕ)
    (d v : ℤ) (dx : diff (fun i=>(X i:ℤ))=Q*d)
    (low : diff (fun i=>(((X i+s)%Q:ℕ):ℤ))=Q*v)
    (lo : -2≤v-2*d) (hi : v-2*d≤2) :
    ∃ b : Fin 3→Fin 2, place Q s (X 0) (b 0)+place Q s (X 2) (b 2)=2*place Q s (X 1) (b 1) := by
  obtain ⟨b,hb⟩ := bit_word _ lo hi
  refine ⟨b,?_⟩
  have rep (i : Fin 3) : (place Q s (X i) (b i):ℤ) =
      2*(X i)+s-(((X i+s)%Q:ℕ):ℤ)+Q*(b i).val := by
    have hd : (Q:ℤ)*(((X i+s)/Q:ℕ):ℤ)+(((X i+s)%Q:ℕ):ℤ)=X i+s := by
      exact_mod_cast Nat.div_add_mod (X i+s) Q
    dsimp [place]; push_cast at hd ⊢; linear_combination hd
  unfold diff at dx low hb
  zify
  rw [rep,rep,rep]
  linear_combination 2*dx-low+(Q:ℤ)*hb

private lemma plateau {t : ℤ} (a b c : ℤ) (ab : a+c=2*b)
    (p r v : ℤ) (pb : 0≤p ∧ p≤1) (rb : 0≤r ∧ r≤1) (vb : 0≤v ∧ v≤1)
    (pc : p=1 ↔ a<t) (rc : r=1 ↔ b<t) (vc : v=1 ↔ c<t) :
    p+v-2*r≠2 ∧ p+v-2*r≠ -2 := by omega

/-- Algebraic carry rule. At odd upper bins either color is allowed in the band.
At even upper bins the deterministic monotone choice eliminates the remaining
alternating three-color patterns. -/
private lemma signs {q l u : ℤ} (hq : 0<q) (ul : u≤2*l) (uq : 2*u<q+l)
    (low e : Fin 3→ℤ) (m : ℤ) (line : diff low=q*m)
    (lr : ∀ i,0≤low i ∧ low i<q) (er : ∀ i,0≤e i ∧ e i≤1)
    (left : ∀ i, e i=0 → l≤low i) (right : ∀i,e i=1 → low i≤u) :
    (-1≤m ∧ m≤1) ∧ (m=1 → diff e≤0) ∧ (m= -1 → 0≤diff e) := by
  have lb := diff_bounds hq low lr
  have bound : -1≤m ∧ m≤1 := by
    rw [line] at lb
    constructor
    · by_contra! hm; nlinarith only [lb.1,mul_le_mul_of_nonneg_left (show m≤ -2 by omega) hq.le]
    · by_contra! hm; nlinarith only [lb.2,mul_le_mul_of_nonneg_left (show 2≤m by omega) hq.le]
  have signpos (hm : m=1) : diff e≤0 := by
    rw [hm,mul_one] at line
    have r0:=lr 0; have r1:=lr 1; have r2:=lr 2
    have e0:=er 0; have e1:=er 1; have e2:=er 2
    have l1:=left 1; have u0:=right 0; have u2:=right 2
    unfold diff at *; omega
  have signneg (hm : m= -1) : 0≤diff e := by
    rw [hm,mul_neg_one] at line
    have r0:=lr 0; have r1:=lr 1; have r2:=lr 2
    have e0:=er 0; have e1:=er 1; have e2:=er 2
    have u1:=right 1; have l0:=left 0; have l2:=left 2
    unfold diff at *; omega
  exact ⟨bound,signpos,signneg⟩

private lemma rule_two {q l u t : ℤ} (hq : 0<q) (ul : u≤2*l) (uq : 2*u<q+l)
    (low e a : Fin 3→ℤ) (m v : ℤ) (line : diff low=q*m)
    (lr : ∀ i,0≤low i ∧ low i<q) (er : ∀ i,0≤e i ∧ e i≤1)
    (ar : ∀ i,0≤a i ∧ a i≤1)
    (left : ∀ i, e i=0 → l≤low i) (right : ∀i,e i=1 → low i≤u)
    (mon : ∀i, (a i+e i)%2=0 → (e i=1 ↔ low i<t))
    (two : 2*v=m+diff a) (ee : diff e=2 ∨ diff e= -2) :
    -2≤v+diff e ∧ v+diff e≤2 := by
  obtain ⟨mb,mp,mn⟩ := signs hq ul uq low e m line lr er left right
  have a0:=ar 0; have a1:=ar 1; have a2:=ar 2
  have e0:=er 0; have e1:=er 1; have e2:=er 2
  by_contra! bad
  have hz : m=0 := by unfold diff at two; omega
  have phases : ∀i,(a i+e i)%2=0 := by
    have same : a 0=e 0 ∧ a 1=e 1 ∧ a 2=e 2 := by unfold diff at *; omega
    intro i; fin_cases i <;> first | exact (show (a 0+e 0)%2=0 by omega) | exact (show (a 1+e 1)%2=0 by omega) | exact (show (a 2+e 2)%2=0 by omega)
  rw [hz,mul_zero] at line
  have block := plateau _ _ _ (by unfold diff at line; omega) _ _ _ e0 e1 e2
    (mon 0 (phases 0)) (mon 1 (phases 1)) (mon 2 (phases 2))
  unfold diff at ee
  omega

private theorem nat_rep (v q : ℕ) : (v:ℤ)=q*((v/q:ℕ):ℤ)+((v%q:ℕ):ℤ) := by
  exact_mod_cast (Nat.div_add_mod v q).symm

/-- Every ordinary midpoint in the colored union gives a compatible placed
midpoint at the original or the doubled radix, unless the old defect vanishes. -/
theorem midpoint {q s l u t : ℕ} (hq : 0<q) (band : Admissible q l u)
    (X : Fin 3→ℕ) (E : Fin 3→Fin 2)
    (colors : ∀i,color q s l u t (X i+q*(E i).val) (E i))
    (line : X 0+q*(E 0).val+(X 2+q*(E 2).val)=2*(X 1+q*(E 1).val)) :
    X 0+X 2=2*X 1 ∨
    (∃ b : Fin 3→Fin 2, place q s (X 0) (b 0)+place q s (X 2) (b 2)=2*place q s (X 1) (b 1)) ∨
    (∃ b : Fin 3→Fin 2, place (2*q) s (X 0) (b 0)+place (2*q) s (X 2) (b 2)=
      2*place (2*q) s (X 1) (b 1)) := by
  let e : Fin 3→ℤ := fun i=>(E i).val
  let low : Fin 3→ℤ := fun i=>((X i+s)%q:ℕ)
  let high : Fin 3→ℤ := fun i=>((X i+s)/q:ℕ)
  let a : Fin 3→ℤ := fun i=>(((X i+s)/q)%2:ℕ)
  let high₂ : Fin 3→ℤ := fun i=>(((X i+s)/q)/2:ℕ)
  let low₂ : Fin 3→ℤ := fun i=>((X i+s)%(2*q):ℕ)
  have q0 : (0:ℤ)<q := by exact_mod_cast hq
  have er (i) : 0≤e i ∧ e i≤1 := by dsimp [e]; have := (E i).isLt; omega
  have ar (i) : 0≤a i ∧ a i≤1 := by dsimp [a]; omega
  have lr (i) : 0≤low i ∧ low i<q := by
    dsimp [low]; exact ⟨Nat.cast_nonneg _,by exact_mod_cast Nat.mod_lt (X i+s) hq⟩
  have orig (i) : (X i:ℤ)+s=q*high i+low i := by
    simpa only [Nat.cast_add] using nat_rep (X i+s) q
  have hal (i) : high i=2*high₂ i+a i := by simpa only [Nat.cast_ofNat] using nat_rep ((X i+s)/q) 2
  have cr (i) := colors i
  have cform (i) : ((X i+q*(E i).val+s)%q)=((X i+s)%q) ∧
      ((X i+q*(E i).val+s)/q)=((X i+s)/q)+(E i).val := by
    rw [show X i+q*(E i).val+s=X i+s+q*(E i).val by omega]
    simp [Nat.add_mul_div_left,hq]
  have L (i) (ei:e i=0) : (l:ℤ)≤low i := by
    have er' : (E i).val=0 := by dsimp [e] at ei; omega
    have wt := (cr i).1 er'
    rw [(cform i).1] at wt
    dsimp only [low,e]; exact_mod_cast wt
  have U (i) (ei:e i=1) : low i≤(u:ℤ) := by
    have er' : (E i).val=1 := by dsimp [e] at ei; omega
    have wt := (cr i).2.1 er'
    rw [(cform i).1] at wt
    dsimp only [low,e]; exact_mod_cast wt
  have mon (i) (even:(a i+e i)%2=0) : e i=1 ↔ low i<(t:ℤ) := by
    have ev : (high i+e i)%2=0 := by have := hal i; omega
    have ev' : (((X i+s)/q)+(E i).val)%2=0 := by dsimp only [high,e] at ev; exact_mod_cast ev
    have wt := (cr i).2.2 (by rwa [(cform i).2])
    rw [(cform i).1] at wt
    dsimp only [low,e]; exact_mod_cast wt
  have dx : diff (fun i=>(X i:ℤ))=q*(-diff e) := by
    zify at line
    dsimp [diff,e]; linear_combination line
  let m := -diff e-diff high
  have lm : diff low=q*m := by
    dsimp [m,diff] at *
    linear_combination dx-orig 0-orig 2+2*orig 1
  have ul : (u:ℤ)≤2*l := by exact_mod_cast band.2.2.1
  have uq : (2:ℤ)*u<q+l := by exact_mod_cast band.2.2.2
  obtain ⟨mb,mp,mn⟩ := signs q0 ul uq low e m lm lr er L U
  have v0:=er 0; have v1:=er 1; have v2:=er 2
  have eb : -2≤diff e ∧ diff e≤2 := by dsimp [diff];omega
  by_cases ez : diff e=0
  · left; rw [ez,neg_zero,mul_zero] at dx; unfold diff at dx; dsimp only at dx; omega
  by_cases one : diff e=1 ∨ diff e= -1
  · right; left; exact compatible hq s X (-diff e) m dx lm (by omega) (by omega)
  right; right
  have es : diff e=2 ∨ diff e= -2 := by omega
  let d := -(diff e)/2
  have de : 2*d= -diff e := by dsimp [d]; omega
  have low_def (i) : low₂ i=low i+q*a i := by
    have hr := nat_rep (X i+s) (2*q)
    have same : ((X i+s)/(2*q):ℕ)=((X i+s)/q)/2 := by rw [Nat.div_div_eq_div_mul,mul_comm]
    rw [same] at hr
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hr
    dsimp [low₂,high₂] at *
    linear_combination orig i-hr+(q:ℤ)*hal i
  let v := d-diff high₂
  have vv : 2*v=m+diff a := by
    dsimp [v,m,diff] at *
    linear_combination de+hal 0+hal 2-2*hal 1
  have sz := rule_two q0 ul uq low e a m v lm lr er ar L U mon vv es
  apply compatible (by omega : 0<2*q) s X d v
  · push_cast; linear_combination dx-(q:ℤ)*de
  · change diff low₂=(↑(2*q):ℤ)*v; push_cast
    unfold diff at lm vv ⊢
    rw [low_def,low_def,low_def]
    linear_combination lm-(q:ℤ)*vv
  · omega
  · omega

private def triple (a b c i : ℕ) := if i=0 then a else if i=1 then b else c

private theorem triple_support (a b c : ℕ) : support 3 (triple a b c)={a,b,c} := by
  ext z
  simp only [support,mem_image,mem_range,mem_insert,mem_singleton]
  constructor
  · rintro ⟨j,hj,rfl⟩; interval_cases j <;> simp [triple]
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩

private theorem ordered_witness {Q s a b c : ℕ} (A : Finset ℕ) (ha:a∈A) (hb:b∈A) (hc:c∈A)
    (i j k : Fin 2) (lt : place Q s a i<place Q s b j)
    (eq : place Q s a i+place Q s c k=2*place Q s b j) : {a,b,c}∈witnesses 3 Q s A := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr (by simp [Finset.insert_subset_iff,ha,hb,hc]),triple a b c,(triple_support ..).symm,?_⟩
  refine ⟨fun n=>if n=0 then i else if n=1 then j else k,
    place Q s a i,place Q s b j-place Q s a i,by omega,?_⟩
  intro n hn
  interval_cases n <;> simp [triple] <;> omega

private theorem member_witness {Q s : ℕ} (hq : 0<Q) (A : Finset ℕ)
    (X : Fin 3→ℕ) (hx : ∀i,X i∈A) (different : X 0≠X 1 ∨ X 1≠X 2)
    (b : Fin 3→Fin 2) (eq : place Q s (X 0) (b 0)+place Q s (X 2) (b 2)=2*place Q s (X 1) (b 1)) :
    {X 0,X 1,X 2}∈witnesses 3 Q s A := by
  let y := fun i : Fin 3 =>place Q s (X i) (b i)
  change y 0+y 2=2*y 1 at eq
  by_cases lt : y 0<y 1
  · exact ordered_witness A (hx 0) (hx 1) (hx 2) _ _ _ lt eq
  have non : y 0≠y 1 := by
    intro e
    have e' : y 1=y 2 := by omega
    have eq1 : (X 0,b 0)=(X 1,b 1) := Erdos142InsertedDigit.place_injective hq s e
    have eq2 : (X 1,b 1)=(X 2,b 2) := Erdos142InsertedDigit.place_injective hq s e'
    exact different.elim (fun h=>h (congrArg Prod.fst eq1)) (fun h=>h (congrArg Prod.fst eq2))
  have yy := ordered_witness A (hx 2) (hx 1) (hx 0) (b 2) (b 1) (b 0)
    (show y 2<y 1 by omega) (show y 2+y 0=2*y 1 by omega)
  convert yy using 1; ext z; simp; tauto

noncomputable def choices (q s l u t : ℕ) (A : Finset ℕ) :=
  (A ×ˢ (univ : Finset (Fin 2))).filter fun z=>color q s l u t (z.1+q*z.2.val) z.2

def output (q : ℕ) (z : ℕ×Fin 2) := z.1+q*z.2.val

private theorem safe_cap {q s l u t : ℕ} (hq : 0<q) (band : Admissible q l u)
    (A B : Finset ℕ) (sub : B⊆A) (cap : APFree 3 A)
    (blocked : ∀U⊆B,U∉witnesses 3 q s A ∧ U∉witnesses 3 (2*q) s A) :
    APFree 3 ((choices q s l u t B).image (output q)) := by
  classical
  intro a d run
  by_contra! nd
  have pick (i : Fin 3) := mem_image.mp (run i.val i.isLt)
  choose z hz he using pick
  let X := fun i=> (z i).1
  let E := fun i=>(z i).2
  have hx (i) : X i∈B := (mem_product.mp (mem_filter.mp (hz i)).1).1
  have hx' (i) : X i∈A := sub (hx i)
  have hc (i) : color q s l u t (X i+q*(E i).val) (E i) := (mem_filter.mp (hz i)).2
  have e₀ := he 0; have e₁ := he 1; have e₂ := he 2
  change X 0+q*(E 0).val=a+0*d at e₀
  change X 1+q*(E 1).val=a+1*d at e₁
  change X 2+q*(E 2).val=a+2*d at e₂
  have diff : X 0≠X 1 ∨ X 1≠X 2 := by
    by_contra! same
    have a0 := (E 0).isLt; have a1 := (E 1).isLt; have a2 := (E 2).isLt
    rcases (show (E 0).val=0 ∨ (E 0).val=1 by omega) with h0|h0 <;>
      rcases (show (E 1).val=0 ∨ (E 1).val=1 by omega) with h1|h1 <;>
      rcases (show (E 2).val=0 ∨ (E 2).val=1 by omega) with h2|h2 <;>
      simp [h0,h1,h2] at e₀ e₁ e₂ <;> omega
  have forb := blocked {X 0,X 1,X 2} (by simp [Finset.insert_subset_iff,hx])
  rcases midpoint hq band X E hc (by omega) with old|⟨b,bm⟩|⟨b,bm⟩
  · have first := Erdos142UnitGap.of_free cap _ (hx' 0) _ (hx' 1) _ (hx' 2) old
    omega
  · exact forb.1 (member_witness hq A X hx' diff b bm)
  · exact forb.2 (member_witness (by omega) A X hx' diff b bm)

private theorem gap_witness {q s x : ℕ} (hq : 0<q) {A : Finset ℕ} (hx : x∈A) (hy : x+q∈A) :
    {x,x+q}∈witnesses 3 q s A := by
  have l : place q s x 0<place q s x 1 := by dsimp [place]; simp [Nat.mul_add]; omega
  have inc : (x+q+s)/q=(x+s)/q+1 := by
    rw [show x+q+s=x+s+q by omega,Nat.add_div_right _ hq]
  have mid : place q s x 0+place q s (x+q) 0=2*place q s x 1 := by
    dsimp [place]; simp [inc,Nat.mul_add]; omega
  simpa using ordered_witness A hx hx hy 0 1 0 l mid

private theorem safe_bound {q s l u t N : ℕ} (hq : 0<q) (band : Admissible q l u)
    (A B : Finset ℕ) (sub : B⊆A) (fit : A⊆range N) (cap : APFree 3 A)
    (blocked : ∀U⊆B,U∉witnesses 3 q s A ∧ U∉witnesses 3 (2*q) s A) :
    (choices q s l u t B).card≤r 3 (N+q) := by
  let C := choices q s l u t B
  have points {x : ℕ×Fin 2} (mem : x∈C) := (mem_product.mp (mem_filter.mp mem).1).1
  have alone (x) (hx : x∈B) : x+q∉B := by
    intro hy
    exact (blocked {x,x+q} (by simp [Finset.insert_subset_iff,hx,hy])).1 (gap_witness hq (sub hx) (sub hy))
  have inject : Set.InjOn (output q) C := by
    rintro ⟨x,e⟩ hx ⟨y,f⟩ hy eq
    have xm := points hx; have ym := points hy
    change x+q*e.val=y+q*f.val at eq
    have e' := e.isLt; have f' := f.isLt
    have a : x∈B := xm; have b : y∈B := ym
    have ax:=alone x a; have ay:=alone y b
    have eqe : e.val=f.val := by
      by_contra! ne
      rcases (show e.val=0 ∧ f.val=1 ∨ e.val=1 ∧ f.val=0 by omega) with h|h <;>
        simp [h.1,h.2] at eq <;> first | exact ay (eq ▸ a) | exact ax (eq.symm ▸ b)
    rw [eqe] at eq
    exact Prod.ext (Nat.add_right_cancel eq) (Fin.ext eqe)
  rw [←card_image_of_injOn inject]
  apply le_r _ (safe_cap hq band A B sub cap blocked)
  intro n hn
  obtain ⟨⟨x,e⟩,hx,rfl⟩ := mem_image.mp hn
  have r := mem_range.mp (fit (sub (points hx)))
  have ee : e.val≤1 := by have := e.isLt;omega
  have w := Nat.mul_le_mul_left q ee
  simp only [mem_range,output]; omega


noncomputable def bandPoints (q s l u : ℕ) (A : Finset ℕ) :=
  A.filter fun x=>l≤(x+s)%q ∧ (x+s)%q≤u

private noncomputable def raw (q s l u t x : ℕ) (e : Fin 2) : ℕ := by
  classical
  exact if color q s l u t (output q (x,e)) e then 1 else 0

private theorem raw_eq {q : ℕ} (hq : 0<q) (s l u t x : ℕ) (e : Fin 2) :
    raw q s l u t x e = if (e.val=0 → l≤(x+s)%q) ∧ (e.val=1 → (x+s)%q≤u) ∧
      (((x+s)/q+e.val)%2=0 → (e.val=1 ↔ (x+s)%q<t)) then 1 else 0 := by
  classical
  simp [raw,color,output,show x+q*e.val+s=x+s+q*e.val by omega,Nat.add_mul_div_left,hq]

private theorem atoms {q s l u : ℕ} (hq : 0<q) (lu : l≤u) (x : ℕ) :
    2+(if l≤(x+s)%q ∧ (x+s)%q≤u then 1 else 0)≤
    (∑e : Fin 2, raw q s l u l x e)+(∑e : Fin 2,raw q s l u (u+1) x e) := by
  simp only [Fin.sum_univ_two]
  simp [raw_eq hq]
  split_ifs <;> omega

private theorem count_choices (q s l u t : ℕ) (A : Finset ℕ) :
    (choices q s l u t A).card=∑x∈A,∑e : Fin 2,raw q s l u t x e := by
  classical
  unfold choices raw output
  rw [card_filter,Finset.sum_product]

private theorem counts {q s l u : ℕ} (hq : 0<q) (lu : l≤u) (A : Finset ℕ) :
    2*A.card+(bandPoints q s l u A).card≤
      (choices q s l u l A).card+(choices q s l u (u+1) A).card := by
  classical
  have bound := sum_le_sum (s:=A) (fun x _ => atoms (s:=s) hq lu x)
  rw [count_choices,count_choices]
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at bound
  unfold bandPoints
  rw [card_filter,Nat.mul_comm 2]
  exact bound

private theorem witness_size {q s : ℕ} {A T : Finset ℕ} (ht : T∈witnesses 3 q s A) :
    T.Nonempty ∧ T.card≤3 := by
  obtain ⟨x,rfl,_⟩ := (mem_filter.mp ht).2
  exact ⟨⟨x 0,mem_image.mpr ⟨0,mem_range.mpr (by decide),rfl⟩⟩,
    card_image_le.trans_eq (card_range _)⟩

/-- Disjoint compatible source supports at either radius pay for the gain in
the band. The coefficient nine accounts for at most three erased source sites
per support in both the base count and the additional band count. -/
theorem band_packing {q s l u N : ℕ} (hq : 0<q) (band : Admissible q l u)
    (A : Finset ℕ) (fit : A⊆range N) (cap : APFree 3 A) :
    ∃ M⊆witnesses 3 q s A ∪ witnesses 3 (2*q) s A, (M:Set (Finset ℕ)).Pairwise Disjoint ∧
      2*A.card+(bandPoints q s l u A).card≤2*r 3 (N+q)+9*M.card := by
  classical
  let F := witnesses 3 q s A ∪ witnesses 3 (2*q) s A
  obtain ⟨M,sub,dis,hit,loss⟩ := maximal F 3 (fun T ht=>(mem_union.mp ht).elim witness_size witness_size)
  let E := M.biUnion id
  let B := A\E
  have subB : B⊆A := sdiff_subset
  have blocked (U) (hu : U⊆B) : U∉witnesses 3 q s A ∧ U∉witnesses 3 (2*q) s A := by
    have out : U∉F := by
      intro mem
      obtain ⟨x,hx,hm⟩ := hit U mem
      exact (mem_sdiff.mp (hu hx)).2 hm
    simpa [F] using out
  have first := safe_bound (s:=s) (t:=l) hq band A B subB fit cap blocked
  have second := safe_bound (s:=s) (t:=u+1) hq band A B subB fit cap blocked
  have count := counts (s:=s) hq band.1 B
  have damage : A.card≤B.card+E.card := card_le_card_sdiff_add_card
  have bandLost : (bandPoints q s l u A)\E⊆bandPoints q s l u B := by
    intro x hx; obtain ⟨inA,hE⟩ := mem_sdiff.mp hx
    obtain ⟨orig,rng⟩ := mem_filter.mp inA
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨orig,hE⟩,rng⟩
  have bandCost := card_le_card_sdiff_add_card (s:=bandPoints q s l u A) (t:=E)
  have bandKeep := card_le_card bandLost
  exact ⟨M,sub,dis,by change E.card≤_ at loss; omega⟩

end Erdos142CarryPalette
