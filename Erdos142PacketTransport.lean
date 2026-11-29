import Erdos142ExteriorPackets

/-! Local replacement by translated packets of arbitrary diameter. -/
namespace Erdos142PacketTransport
open Finset Erdos142General Erdos142ExteriorSquare Erdos142ExteriorPackets
open scoped Classical
noncomputable section

private abbrev Tag (k : ℕ) (Q : Finset ℕ) := Fin k × Fin k × Fin k × Q × Q

private def offset (i j l b c : ℕ) : ℝ :=
  b+((l:ℝ)-i)/((j:ℝ)-i)*((c:ℝ)-b)

private def centers (k : ℕ) (Q : Finset ℕ) : Finset ℝ :=
  (univ : Finset (Tag k Q)).image
    (fun t=>offset t.1 t.2.1 t.2.2.1 t.2.2.2.1.val t.2.2.2.2.val)

private theorem centers_size (k : ℕ) (Q : Finset ℕ) : (centers k Q).card≤k^3*Q.card^2 := by
  exact (card_image_le ..).trans_eq (by simp [Tag,pow_succ];ring)

private def selected (k w : ℕ) (Q : Finset ℕ) (j x : ℕ) : Prop :=
  ∃c∈centers k Q, |(x:ℝ)-(j:ℝ)*w-c|≤((k:ℝ)+1)*w

private theorem location {k w n a d i j l x z b c : ℕ} {Q : Finset ℕ}
    (ik : i<k) (jk : j<k) (lk : l<k) (lt : i<j) (qb : b∈Q) (qc : c∈Q)
    (xb : x∈Ico (n*w) (n*w+w)) (zb : z∈Ico (n*w) (n*w+w))
    (xi : a+i*d=x+b) (zj : a+j*d=z+c) : selected k w Q n (a+l*d) := by
  let f : ℝ := ((l:ℝ)-i)/((j:ℝ)-i)
  have ij : (i:ℝ)+1≤j := by exact_mod_cast lt
  have den : 0<(j:ℝ)-i := by linarith
  have absf : |f|≤k := by
    rw [abs_le]
    dsimp [f]
    constructor
    · apply (le_div_iff₀ den).mpr
      have h := mul_le_mul_of_nonneg_left (show (1:ℝ)≤j-i by linarith) (Nat.cast_nonneg k : (0:ℝ)≤k)
      have hi : (i:ℝ)≤k := by exact_mod_cast ik.le
      linarith only [h,hi,(Nat.cast_nonneg l : (0:ℝ)≤l)]
    · apply (div_le_iff₀ den).mpr
      have h := mul_le_mul_of_nonneg_left (show (1:ℝ)≤j-i by linarith) (Nat.cast_nonneg k : (0:ℝ)≤k)
      have hl : (l:ℝ)≤k := by exact_mod_cast lk.le
      linarith only [h,hl,(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  have scale : f*((j:ℝ)-i)=l-i := div_mul_cancel₀ _ (ne_of_gt den)
  have eq1 : (a:ℝ)+i*d=x+b := by exact_mod_cast xi
  have eq2 : (a:ℝ)+j*d=z+c := by exact_mod_cast zj
  have ident : ((a+l*d:ℕ):ℝ)-(n:ℝ)*w-offset i j l b c =
      ((x:ℝ)-n*w)+f*((z:ℝ)-x) := by
    dsimp only [offset]
    change _-_-((b:ℝ)+f*((c:ℝ)-b))=_
    push_cast
    linear_combination eq1+f*(eq2-eq1)-(d:ℝ)*scale
  have xl : (n:ℝ)*w≤x := by exact_mod_cast (mem_Ico.mp xb).1
  have xr : (x:ℝ)<n*w+w := by exact_mod_cast (mem_Ico.mp xb).2
  have zl : (n:ℝ)*w≤z := by exact_mod_cast (mem_Ico.mp zb).1
  have zr : (z:ℝ)<n*w+w := by exact_mod_cast (mem_Ico.mp zb).2
  have local1 : |(x:ℝ)-n*w|≤w := abs_le.mpr (by constructor <;> linarith)
  have local2 : |(z:ℝ)-x|≤w := abs_le.mpr (by constructor <;> linarith)
  refine ⟨offset i j l b c,mem_image.mpr ⟨(⟨i,ik⟩,⟨j,jk⟩,⟨l,lk⟩,⟨b,qb⟩,⟨c,qc⟩),mem_univ _,rfl⟩,?_⟩
  rw [ident]
  calc
    _ ≤ |(x:ℝ)-n*w|+|f*((z:ℝ)-x)| := abs_add_le .. 
    _ ≤ (w:ℝ)+k*w := by rw [abs_mul];gcongr
    _ = _ := by ring

private theorem charged {k w : ℕ} (hw : 0<w) (Q : Finset ℕ) (n x : ℕ) :
    ((range n).filter (fun v=>selected k w Q v x)).card≤(2*(k+1)+1)*(k^3*Q.card^2) := by
  classical
  let B (c : ℝ) : Finset ℕ := (range n).filter (fun j : ℕ=>|(x:ℝ)-(j:ℝ)*w-c|≤((k:ℝ)+1)*w)
  have one (c : ℝ) : (B c).card≤2*(k+1)+1 := by
    rcases (B c).eq_empty_or_nonempty with eq|ne
    · simp [eq]
    let v := (B c).min' ne
    have vlo := (abs_le.mp (mem_filter.mp ((B c).min'_mem ne)).2).2
    have inc : B c⊆Icc v (v+2*(k+1)) := by
      intro j hj
      have high := (abs_le.mp (mem_filter.mp hj).2).1
      have vw : (0:ℝ)<w := by exact_mod_cast hw
      have bound : ((j:ℝ)-(v:ℝ))*w≤(2*((k:ℝ)+1))*w := by
        change (x:ℝ)-(v:ℝ)*w-c≤_ at vlo
        linarith only [vlo,high]
      have jv := (mul_le_mul_iff_left₀ vw).mp bound
      exact mem_Icc.mpr ⟨(B c).min'_le _ hj,by exact_mod_cast (show (j:ℝ)≤v+2*(k+1) by linarith)⟩
    have bound := card_le_card inc
    rw [Nat.card_Icc] at bound
    omega
  have incl : ((range n).filter (fun v=>selected k w Q v x))⊆(centers k Q).biUnion B := by
    intro v hv
    obtain ⟨c,hc,inside⟩ := (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨(mem_filter.mp hv).1,inside⟩⟩
  calc
    _ ≤ _ := (card_le_card incl).trans card_biUnion_le
    _ ≤ ∑_c∈centers k Q,(2*(k+1)+1) := sum_le_sum (fun c _=>one c)
    _ = (2*(k+1)+1)*(centers k Q).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (centers_size k Q)

private theorem join {k w n N : ℕ} {Q A X U S : Finset ℕ}
    (us : U⊆A\(A.filter (selected k w Q n))) (uf : APFree k U)
    (loc : X⊆Ico (n*w) (n*w+w))
    (places : ∀y∈S,∃t∈X,y∈Q.image (t+·) ∧ y<N) (sf : APFree k S)
    (safe : ∀y∈S,APFree k (insert y U)) : APFree k (U∪S) := by
  intro a diff row
  by_cases all : ∀i<k,a+i*diff∈S
  · exact sf a diff all
  push Not at all
  obtain ⟨l,lk,lo⟩ := all
  have old := mem_sdiff.mp (us ((mem_union.mp (row l lk)).resolve_right lo))
  have absent : ¬selected k w Q n (a+l*diff) := fun h=>old.2 (mem_filter.mpr ⟨old.1,h⟩)
  have one {i j : ℕ} (ik : i<k) (jk : j<k) (lt : i<j) (is : a+i*diff∈S) (js : a+j*diff∈S) : False := by
    obtain ⟨x,hx,xi,_⟩ := places _ is
    obtain ⟨z,hz,zj,_⟩ := places _ js
    obtain ⟨b,qb,eq1⟩ := mem_image.mp xi
    obtain ⟨c,qc,eq2⟩ := mem_image.mp zj
    exact absent (location ik jk lk lt qb qc (loc hx) (loc hz) eq1.symm eq2.symm)
  by_cases any : ∃i<k,a+i*diff∈S
  · obtain ⟨i,ik,is⟩ := any
    apply safe _ is a diff
    intro j jk
    rcases mem_union.mp (row j jk) with uy|sy
    · exact mem_insert_of_mem uy
    · have eq : i=j := by
        rcases lt_trichotomy i j with lt|eq|gt
        · exact (one ik jk lt is sy).elim
        · exact eq
        · exact (one jk ik gt sy is).elim
      simp [eq]
  · exact uf a diff (fun j hj=>(mem_union.mp (row j hj)).resolve_right (fun ye=>any ⟨j,hj,ye⟩))

/-- Starts may lie anywhere on a charted range. Chosen new sites must
lie in the target interval, and all permitted offsets may be arbitrarily large.
No radius or diameter of Q enters the estimate. -/
theorem estimate {k N B w J d : ℕ} (hk : 3≤k) (hw : 0<w) {A Q X : Finset ℕ}
    (ne : Q.Nonempty) (fit : A⊆range N) (cap : APFree k A) (budget : r k N≤A.card+d)
    (starts : X⊆Ico (B*w) ((B+J)*w)) (profit : ∀t∈X,FreshProfit k N A Q t) :
    X.card*r k w≤2*w*(16*Q.card^3)*(J*d+(2*(k+1)+1)*(k^3*Q.card^2)*A.card) := by
  classical
  let I := Ico B (B+J)
  let cell (j : ℕ) := X.filter (fun t=>t/w=j)
  let R (j : ℕ) := A.filter (selected k w Q j)
  have fuel (j : ℕ) : (cell j).card*r k w ≤2*w*(16*Q.card^3)*(d+(R j).card) := by
    have loc : cell j⊆Ico (j*w) (j*w+w) := by
      intro t ht
      have div := Nat.div_add_mod t w
      rw [(mem_filter.mp ht).2,Nat.mul_comm w j] at div
      have rem := Nat.mod_lt t hw
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    obtain ⟨V,vs,vf,size⟩ := sample (by omega : 0<k) loc hw
    obtain ⟨T,ts,tally,sep⟩ := separate V Q ne
    have cost := exchange hk (R j) fit cap budget (ts.trans vs)
      (fun a f row=>vf a f (fun i hi=>ts (row i hi))) sep
      (fun t ht=>profit t (mem_filter.mp ht).1)
      (fun U us uf S place sf safe=>join us uf loc place sf safe)
    exact (size.trans (Nat.mul_le_mul_left _ (tally.trans (Nat.mul_le_mul_left _ cost)))).trans_eq (by ring)
  have card : ∑j∈I,(cell j).card=X.card := by
    apply (card_eq_sum_card_fiberwise ?_).symm
    intro t ht
    have loc := mem_Ico.mp (starts ht)
    exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hw).mpr loc.1,(Nat.div_lt_iff_lt_mul hw).mpr loc.2⟩
  have load : (∑j∈I,(R j).card)≤(2*(k+1)+1)*(k^3*Q.card^2)*A.card := by
    calc
      _ = ∑j∈I,∑y∈A, (if selected k w Q j y then 1 else 0 : ℕ) := by simp [R]
      _ = ∑y∈A,∑j∈I, (if selected k w Q j y then 1 else 0 : ℕ) := sum_comm
      _ ≤ ∑_y∈A,(2*(k+1)+1)*(k^3*Q.card^2) := by
        apply sum_le_sum
        intro y _
        simp only [sum_boole,Nat.cast_id]
        apply (card_le_card (show I.filter (fun j=>selected k w Q j y)⊆
          (range (B+J)).filter (fun j=>selected k w Q j y) from
            filter_subset_filter _ (fun j hj=>mem_range.mpr (mem_Ico.mp hj).2))).trans
        exact charged hw Q (B+J) y
      _ = _ := by simp [Nat.mul_comm]
  have ic : I.card=J := by simp [I]
  have all := sum_le_sum (s:=I) (fun j _=>fuel j)
  rw [←sum_mul,card,←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,ic] at all
  exact all.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left load _))

end
end Erdos142PacketTransport
