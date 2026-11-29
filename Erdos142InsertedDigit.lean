import Erdos142DefectPatterns
import Erdos142Summatory

/-! Insert a free binary digit above an arbitrary integer radix. If doubling
the interval loses a fixed fraction, every small radix must support many
disjoint tuples with second differences in its signed three-element list. -/
noncomputable section
namespace Erdos142InsertedDigit
open Finset Erdos142General Erdos142DefectPatterns
open scoped Classical

def place (q s x : ℕ) (b : Fin 2) := x+q*((x+s)/q+b.val)

private theorem representation (q s x : ℕ) (b : Fin 2) :
    place q s x b+s = q*(2*((x+s)/q)+b.val)+(x+s)%q := by
  have split := Nat.div_add_mod (x+s) q
  dsimp only [place]
  nlinarith only [split]

theorem place_injective {q : ℕ} (hq : 0<q) (s : ℕ) :
    Function.Injective (fun z : ℕ×Fin 2=>place q s z.1 z.2) := by
  rintro ⟨x,b⟩ ⟨y,c⟩ eq
  change place q s x b=place q s y c at eq
  have encoded := (representation q s x b).symm.trans
    ((congrArg (·+s) eq).trans (representation q s y c))
  have high := congrArg (·/q) encoded
  simp only [Nat.mul_add_div hq,Nat.div_eq_of_lt (Nat.mod_lt _ hq),Nat.add_zero] at high
  have hb := b.isLt
  have hc := c.isLt
  have halves : (x+s)/q=(y+s)/q := by omega
  have bits : b.val=c.val := by omega
  rw [halves,bits] at encoded
  have rest := Nat.add_left_cancel encoded
  have sx := Nat.div_add_mod (x+s) q
  have sy := Nat.div_add_mod (y+s) q
  rw [halves,rest] at sx
  exact Prod.ext (by omega) (Fin.ext bits)

def Witness (k q s : ℕ) (x : ℕ→ℕ) :=
  ∃ b : ℕ→Fin 2, ∃ a d : ℕ, 0<d ∧ ∀j<k,place q s (x j) (b j)=a+j*d

def witnesses (k q s : ℕ) (A : Finset ℕ) :=
  A.powerset.filter (fun T=>∃ x : ℕ→ℕ, T=support k x ∧ Witness k q s x)

/-- Each matched set is the support of a lifted positive-step progression.
This finite loss estimate applies before imposing progression-freeness. -/
theorem packing {k q s W : ℕ} (hk : 3≤k) (hq : 0<q) (A : Finset ℕ)
    (fit : ∀x∈A,∀ b : Fin 2,place q s x b<W) :
    ∃M⊆witnesses k q s A, (M:Set (Finset ℕ)).Pairwise Disjoint ∧
      2*A.card≤r k W+2*k*M.card := by
  classical
  let F := witnesses k q s A
  have small (T) (ht : T∈F) : T.Nonempty ∧ T.card≤k := by
    obtain ⟨x,rfl,_⟩ := (mem_filter.mp ht).2
    exact ⟨⟨x 0,mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩,card_image_le.trans_eq (card_range k)⟩
  obtain ⟨M,sub,dis,meet,cost⟩ := maximal F k small
  let B := A \ M.biUnion id
  let Y := (B ×ˢ (univ : Finset (Fin 2))).image (fun z=>place q s z.1 z.2)
  have cap : APFree k Y := by
    intro a d line
    by_contra nz
    have pick (j : ℕ) : ∃ x : ℕ×Fin 2,j<k → x.1∈B ∧ place q s x.1 x.2=a+j*d := by
      by_cases h : j<k
      · obtain ⟨z,hz,eq⟩ := mem_image.mp (line j h)
        exact ⟨z,fun _=>⟨(mem_product.mp hz).1,eq⟩⟩
      · exact ⟨(0,0),fun hj=>False.elim (h hj)⟩
    choose z hz using pick
    let x (j : ℕ) := (z j).1
    have clear : support k x⊆B := by
      intro y hy; obtain ⟨j,hj,rfl⟩ := mem_image.mp hy; exact (hz j (mem_range.mp hj)).1
    have actual : support k x∈F := mem_filter.mpr
      ⟨mem_powerset.mpr (clear.trans sdiff_subset),x,rfl,(fun j=>(z j).2),a,d,Nat.pos_of_ne_zero nz,
        fun j hj=>(hz j hj).2⟩
    obtain ⟨v,hv,blocked⟩ := meet _ actual
    exact (mem_sdiff.mp (clear hv)).2 blocked
  have bound : Y⊆range W := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (fit _ (mem_sdiff.mp (mem_product.mp hz).1).1 _)
  have count := le_r bound cap
  have cardY : Y.card=B.card*2 := by
    dsimp only [Y]
    rw [card_image_of_injective _ (place_injective hq s)]
    simp
  have lost := card_le_card_sdiff_add_card (s:=A) (t:=M.biUnion id)
  change A.card≤B.card+(M.biUnion id).card at lost
  rw [cardY] at count
  exact ⟨M,sub,dis,by nlinarith only [cost,count,lost]⟩

def delta (x y z : ℕ) : ℤ := (x:ℤ)+z-2*y

/-- A midpoint after insertion can change the old midpoint defect by
exactly one radix in either direction. -/
theorem signed {q s x y z : ℕ} (hq : 0<q) (b c d : Fin 2)
    (mid : place q s x b+place q s z d=2*place q s y c) :
    delta x y z= -(q:ℤ) ∨ delta x y z=0 ∨ delta x y z=q := by
  let h (n : ℕ) : ℤ := ((n+s)/q:ℕ)
  let adjust (n : ℕ) (v : Fin 2) : ℤ := (q:ℤ)*v.val-((n+s)%q:ℕ)
  have formula (n : ℕ) (v : Fin 2) : (place q s n v:ℤ)=2*n+s+adjust n v := by
    have eq : (q:ℤ)*h n+((n+s)%q:ℕ)=(n:ℤ)+s := by
      dsimp only [h]
      exact_mod_cast Nat.div_add_mod (n+s) q
    dsimp [place,adjust]
    dsimp [h] at eq
    linarith only [eq]
  have bounds (n : ℕ) (v : Fin 2) : -(q:ℤ)<adjust n v ∧ adjust n v≤q := by
    have hm : (((n+s)%q:ℕ):ℤ)<q := by exact_mod_cast Nat.mod_lt (n+s) hq
    have hn : (0:ℤ)≤((n+s)%q:ℕ) := by positivity
    have bv : (v.val:ℤ)≤1 := by have := v.isLt; omega
    have mult := mul_le_mul_of_nonneg_left bv (Int.natCast_nonneg q)
    have pos : (0:ℤ)≤(q:ℤ)*v.val := by positivity
    dsimp only [adjust]; rw [mul_one] at mult; omega
  have raw : (place q s x b:ℤ)+place q s z d=2*place q s y c := by exact_mod_cast mid
  have bound : -(2*(q:ℤ))<delta x y z ∧ delta x y z<2*q := by
    rw [formula,formula,formula] at raw
    dsimp [delta]
    have xb := bounds x b; have yb := bounds y c; have zb := bounds z d
    omega
  let n : ℤ := 2*(h y+c.val)-(h x+b.val)-(h z+d.val)
  have multiple : delta x y z=(q:ℤ)*n := by
    dsimp only [place] at raw
    push_cast at raw
    dsimp [delta,n,h]
    linear_combination raw
  have qp : (0:ℤ)<q := by exact_mod_cast hq
  have low : -2<n := by
    by_contra! bad
    have cost := mul_le_mul_of_nonneg_left bad qp.le
    rw [multiple] at bound
    linarith only [cost,bound.1]
  have high : n<2 := by
    by_contra! bad
    have cost := mul_le_mul_of_nonneg_left bad qp.le
    rw [multiple] at bound
    linarith only [cost,bound.2]
  rcases (show n= -1 ∨ n=0 ∨ n=1 by omega) with e|e|e <;> simp [multiple,e]

/-- At least one defect of every matched tuple from a cap is nonzero. -/
theorem nonzero_pattern {k q s : ℕ} (hk : 3≤k) (hq : 0<q)
    (A : Finset ℕ) (cap : APFree k A) (x : ℕ→ℕ) (hit : ∀j<k,x j∈A) (w : Witness k q s x) :
    (∀j,j+2<k → delta (x j) (x (j+1)) (x (j+2))= -(q:ℤ) ∨
      delta (x j) (x (j+1)) (x (j+2))=0 ∨ delta (x j) (x (j+1)) (x (j+2))=q) ∧
    ∃j,j+2<k ∧ delta (x j) (x (j+1)) (x (j+2))≠0 := by
  obtain ⟨b,a,d,pos,line⟩ := w
  refine ⟨fun j hj=>signed hq (b j) (b (j+1)) (b (j+2)) (by
    rw [line _ (by omega),line _ (by omega),line _ (by omega)]; ring),?_⟩
  by_contra! allzero
  have eq (j : ℕ) (hj : j+2<k) : x j+x (j+2)=2*x (j+1) := by
    have h := allzero j hj
    dsimp [delta] at h
    omega
  have first := Erdos142SumsetModel.first_equal (by omega : 2≤k) cap x hit eq
  have second := eq 0 (by omega)
  change x 0+x 2=2*x 1 at second
  have collapse : x 2=x 0 := by omega
  have same (i j : ℕ) (hi : i<3) (hj : j<3) (ne : i≠j) : b i≠b j := by
    intro bb
    have vals (v) (hv : v<3) : x v=x 0 := by interval_cases v <;> first | rfl | omega
    have left := line i (by omega)
    have right := line j (by omega)
    rw [vals i hi,bb] at left
    rw [vals j hj] at right
    have dj : i*d=j*d := Nat.add_left_cancel (left.symm.trans right)
    exact ne (Nat.eq_of_mul_eq_mul_right pos dj)
  have h01 := same 0 1 (by decide) (by decide) (by decide)
  have h02 := same 0 2 (by decide) (by decide) (by decide)
  have h12 := same 1 2 (by decide) (by decide) (by decide)
  have v0 := (b 0).isLt; have v1 := (b 1).isLt; have v2 := (b 2).isLt
  have d01 : (b 0).val≠(b 1).val := fun e=>h01 (Fin.ext e)
  have d02 : (b 0).val≠(b 2).val := fun e=>h02 (Fin.ext e)
  have d12 : (b 1).val≠(b 2).val := fun e=>h12 (Fin.ext e)
  omega


/-- For any translated choice of the low-digit bins the endpoint loss is
bounded by the maximum on just 2q further sites. -/
theorem interval {k N q s : ℕ} (hk : 3≤k) (hs : s<q) (A : Finset ℕ) (fit : A⊆range N) :
    ∃M⊆witnesses k q s A, (M:Set (Finset ℕ)).Pairwise Disjoint ∧
      2*A.card≤r k (2*N)+r k (2*q)+2*k*M.card := by
  have room (x) (hx : x∈A) (b : Fin 2) : place q s x b<2*N+2*q := by
    have lo := mem_range.mp (fit hx)
    have mul := Nat.mul_div_le (x+s) q
    have bit := Nat.mul_le_mul_left q (show b.val≤1 by have := b.isLt; omega)
    dsimp only [place]; rw [Nat.mul_add]
    omega
  obtain ⟨M,sub,dis,count⟩ := packing hk (by omega) A room
  exact ⟨M,sub,dis,count.trans (Nat.add_le_add_right (r_add_le k (2*N) (2*q) (by omega)) _)⟩

/-- Dividing the interval length gives a packing with no endpoint cost. -/
theorem divisor {k N q : ℕ} (hk : 3≤k) (hq : 0<q) (divides : q∣N)
    (A : Finset ℕ) (fit : A⊆range N) :
    ∃M⊆witnesses k q 0 A, (M:Set (Finset ℕ)).Pairwise Disjoint ∧
      2*A.card≤r k (2*N)+2*k*M.card := by
  apply packing hk hq
  obtain ⟨l,rfl⟩ := divides
  intro x hx b
  have lo := mem_range.mp (fit hx)
  have block : x/q<l := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [Nat.mul_comm] using lo)
  have c := Nat.mul_le_mul_left q (show x/q+b.val≤l by have := b.isLt; omega)
  dsimp only [place]; rw [Nat.add_zero]
  omega

/-- Every element of a matched three-site family realizes a signed defect
at the prescribed radix. Repetitions within a tuple are allowed. -/
theorem three_support {q s : ℕ} (hq : 0<q) (A : Finset ℕ) (cap : APFree 3 A)
    (T : Finset ℕ) (hT : T∈witnesses 3 q s A) :
    ∃x∈A,∃y∈A,∃z∈A, T={x,y,z} ∧ (delta x y z=q ∨ delta x y z= -(q:ℤ)) := by
  obtain ⟨subset,body⟩ := mem_filter.mp hT
  obtain ⟨x,rfl,w⟩ := body
  have hits (j) (hj : j<3) : x j∈A := (mem_powerset.mp subset) (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩)
  obtain ⟨all,ne⟩ := nonzero_pattern (by decide) hq A cap x hits w
  obtain ⟨j,hj,hn⟩ := ne
  obtain rfl : j=0 := by omega
  refine ⟨x 0,hits 0 (by decide),x 1,hits 1 (by decide),x 2,hits 2 (by decide),?_,?_⟩
  · ext v
    simp only [support,mem_image,mem_range,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,hi,rfl⟩
      interval_cases i <;> simp
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩
      · exact ⟨2,by decide,rfl⟩
  · rcases all 0 (by decide) with h|h|h
    · exact Or.inr h
    · exact False.elim (hn h)
    · exact Or.inl h

/-- Each radix whose two endpoint strips occupy at most a triadic fraction
of the ambient length has the following common quantitative deficit test. -/
theorem small_radix {k N q s j : ℕ} (hk : 3≤k) (hs : s<q) (room : 3^j*(2*q)≤N)
    (A : Finset ℕ) (fit : A⊆range N) :
    ∃M⊆witnesses k q s A, (M:Set (Finset ℕ)).Pairwise Disjoint ∧
      2^j*(2*A.card)≤2^j*(r k (2*N)+2*k*M.card)+r k N := by
  obtain ⟨M,sub,dis,bound⟩ := interval hk hs A fit
  have width : 2*q≤N/3^j := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa [Nat.mul_comm] using room)
  have thin := (Nat.mul_le_mul_left (2^j) (r_mono k width)).trans (Erdos142Summatory.small_scale hk j)
  exact ⟨M,sub,dis,by nlinarith only [Nat.mul_le_mul_left (2^j) bound,thin]⟩

end Erdos142InsertedDigit
