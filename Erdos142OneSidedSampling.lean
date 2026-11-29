import Erdos142AlmostPeriods

/-! One-sided sampling for a high-value test on H and a low-value test on Q.
The same sample words validate every difference in a large shift family. -/
noncomputable section
namespace Erdos142OneSidedSampling
open Finset Erdos142Bohr Erdos142AlmostSampling Erdos142AlmostPeriods Erdos142EmpiricalMoment
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

private def mark {n : ℕ} {A : Finset G} (L : Finset G) (w : Fin n→A) (x : G) : Prop :=
  ∀i,x-(w i).val∈L

omit [Fintype G] in
private theorem mark_probability {n : ℕ} (A L : Finset G) (x : G) :
    expect (fun w : Fin n→A => if mark L w x then (1:ℝ) else 0)=(avg L A x)^n := by
  let T := univ.filter (fun a : A=>x-a.val∈L)
  have sam : (univ.filter (fun w : Fin n→A => mark L w x)).card=T.card^n := by
    convert Fintype.card_piFinset_const T n using 2
    ext w
    rw [mem_filter,Fintype.mem_piFinset]
    simp [T,mark]
  have sub : T.card=(A.filter (fun a=>x-a∈L)).card := by
    have im : T.image Subtype.val=A.filter (fun a=>x-a∈L) := by
      ext y
      constructor
      · rintro hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        exact mem_filter.mpr ⟨z.property,(mem_filter.mp hz).2⟩
      · intro hy
        obtain ⟨ha,hl⟩ := mem_filter.mp hy
        exact mem_image.mpr ⟨⟨y,ha⟩,mem_filter.mpr ⟨mem_univ _,hl⟩,rfl⟩
    rw [←im,card_image_of_injective _ Subtype.val_injective]
  simp only [Erdos142EmpiricalMoment.expect,sum_boole,sam,sub,avg,Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,
    Fintype.card_coe,Nat.cast_pow,div_pow]
  apply congrArg (fun U : Finset G => (U.card:ℝ)^n/(A.card:ℝ)^n)
  ext y
  simp

private def loss {n : ℕ} {A : Finset G} (L H Q : Finset G) (w : Fin n→A) : ℝ :=
  ((H.filter (fun x=>¬mark L w x)).card:ℝ)+(Q.filter (mark L w)).card

omit [Fintype G] in
private theorem expected_loss (A L H Q : Finset G) (hA : A.Nonempty) (n : ℕ) :
    expect (loss (n:=n) (A:=A) L H Q)=
      (∑x∈H,(1-(avg L A x)^n))+∑x∈Q,(avg L A x)^n := by
  have ac : 0<Fintype.card (Fin n→A) := by simp [Fintype.card_pi]; exact pow_pos hA.card_pos _
  have ar : ((Fintype.card (Fin n→A)):ℝ)≠0 := by exact_mod_cast ac.ne'
  have have_not (w : Fin n→A) (x : G) : (if ¬mark L w x then (1:ℝ) else 0)=
      1-(if mark L w x then 1 else 0) := by by_cases ok : mark L w x <;> simp [ok]
  have pos (x : G) : (∑ w : Fin n→A, if mark L w x then (1:ℝ) else 0)/
      Fintype.card (Fin n→A)=(avg L A x)^n := mark_probability A L x
  have neg (x : G) : (∑ w : Fin n→A, if ¬mark L w x then (1:ℝ) else 0)/
      Fintype.card (Fin n→A)=1-(avg L A x)^n := by
    simp only [have_not,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sub_div,div_self ar,pos]
  dsimp only [Erdos142EmpiricalMoment.expect,loss]
  simp_rw [←sum_boole (R:=ℝ)]
  rw [sum_add_distrib,add_div]
  congr 1
  · rw [sum_comm,sum_div]; apply sum_congr rfl; exact fun x _=>neg x
  · rw [sum_comm,sum_div]; apply sum_congr rfl; exact fun x _=>pos x

/-- If an n-fold all-success test has at most E expected errors, there is a
large family X⊆S such that at most 4E inputs from H hit Q after any shift in
X−X. Localizing S bounds the sampling cost using A+S. -/
theorem shifts (A L H Q S : Finset G) (hA : A.Nonempty) (hS : S.Nonempty) (n : ℕ) {E : ℝ}
    (nonneg : 0≤E) (budget : (∑x∈H,(1-(avg L A x)^n))+(∑x∈Q,(avg L A x)^n)≤E) :
    ∃X⊆S, A.card^n*S.card≤2*(A+S).card^n*X.card ∧ ∀a∈X,∀b∈X,
      ((H.filter (fun x=>x+a-b∈Q)).card:ℝ)≤4*E := by
  let W := univ.filter (fun w : Fin n→A=>loss L H Q w≤2*E)
  have half : A.card^n≤2*W.card := good_of_expect A hA (loss L H Q) nonneg (fun _=>by dsimp [loss]; positivity)
    ((expected_loss A L H Q hA n).le.trans budget)
  obtain ⟨v,X,sub,words,big⟩ := common_words A S hA hS W
  refine ⟨X,sub,?_,?_⟩
  · nlinarith only [Nat.mul_le_mul_right S.card half,big]
  · intro a ha b hb
    obtain ⟨u,hu,au⟩ := words a ha
    obtain ⟨w,hw,bw⟩ := words b hb
    let Bad := H.filter (fun x=>x+a-b∈Q)
    let C := H.filter (fun x=>¬mark L u x)
    let D := Q.filter (mark L w)
    have shift (x : G) (ok : mark L u x) : mark L w (x+a-b) := by
      intro i
      have eq : x+a-b-(w i).val=x-(u i).val := by linear_combination (norm:=abel) bw i - au i
      exact eq ▸ ok i
    have small : Bad⊆C∪D.image (fun x=>x-a+b) := by
      intro x hx
      obtain ⟨inH,inQ⟩ := mem_filter.mp hx
      by_cases ok : mark L u x
      · exact mem_union_right _ (mem_image.mpr ⟨x+a-b,mem_filter.mpr ⟨inQ,shift x ok⟩,by abel⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨inH,ok⟩)
    have total := (card_le_card small).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
    have lc := (mem_filter.mp hu).2
    have ld := (mem_filter.mp hw).2
    change ((Bad.card:ℝ))≤_
    have tr : (Bad.card:ℝ)≤C.card+D.card := by exact_mod_cast total
    dsimp only [loss] at lc ld
    dsimp only [C,D] at tr
    linarith [Nat.cast_nonneg ((Q.filter (mark L u)).card) (α:=ℝ),
      Nat.cast_nonneg ((H.filter (fun x=>¬mark L w x)).card) (α:=ℝ)]

end Erdos142OneSidedSampling
