import Erdos142SumsetModel
import Erdos142BoxPacking

/-! Complete runs at separated positive integer spacings split a cap into
translates of one box. Enlarging the box by a site on every axis bounds the
density in terms of the number of spacings. -/
noncomputable section
namespace Erdos142LacunaryRuns
open Finset Erdos142General
open scoped Classical Pointwise

def Runs (L h : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x∈A, ∃ b i : ℕ, i<L ∧ x=b+i*h ∧ ∀ j<L,b+j*h∈A

def Separated (L : ℕ) (H : Finset ℕ) : Prop :=
  ∀ h : H, (L-1)*(∑ i∈(Finset.univ : Finset H).filter (fun z => z.val<h.val), i.val)<h.val

def box (L : ℕ) (H : Finset ℕ) : Finset ℕ :=
  (Fintype.piFinset (fun _ : H=>range L)).image (fun w=>∑ i : H,w i*i.val)

private theorem zero_box {L : ℕ} (lp : 0<L) (H : Finset ℕ) : 0∈box L H := by
  exact mem_image.mpr ⟨fun _=>0,Fintype.mem_piFinset.mpr (fun _=>mem_range.mpr lp),by simp⟩

private theorem first_box {L : ℕ} (lp : 0<L) (H : Finset ℕ) (sep : Separated L H)
    {A : Finset ℕ} (nonempty : A.Nonempty) (cover : ∀ h∈H,Runs L h A) :
    ∀ e∈box L H, A.min' nonempty+e∈A := by
  intro e he
  obtain ⟨w,hw,rfl⟩ := mem_image.mp he
  have digit (i : H) : w i<L := mem_range.mp (Fintype.mem_piFinset.mp hw i)
  let b := A.min' nonempty
  let S (t : ℕ) := (univ : Finset H).filter (fun i=>i.val<t)
  let v (t : ℕ) := ∑i∈S t,w i*i.val
  have all (t : ℕ) : b+v t∈A := by
    induction t with
    | zero => simpa [v,S,b] using min'_mem A nonempty
    | succ t ih =>
      by_cases member : t∈H
      · let h : H := ⟨t,member⟩
        have part : S (t+1)=insert h (S t) := by
          ext i
          simp only [S,mem_filter,mem_univ,true_and,mem_insert]
          rw [←Subtype.val_inj]; change i.val<t+1 ↔ i.val=t ∨ i.val<t; omega
        have fresh : h∉S t := by simp [h,S]
        have val : v (t+1)=w h*t+v t := by
          dsimp only [v]; rw [part,sum_insert fresh]
        have width : v t<t := calc
          _ ≤ ∑i∈S t,(L-1)*i.val :=
            sum_le_sum (fun i _=>Nat.mul_le_mul_right _ (by have := digit i; omega))
          _ = (L-1)*∑i∈S t,i.val := (mul_sum ..).symm
          _ < t := sep h
        obtain ⟨a,i,_,pos,line⟩ := cover t member _ ih
        have ab : b≤a := A.min'_le _ (by simpa using line 0 lp)
        have zero : i=0 := by
          by_contra! nz
          have := Nat.le_mul_of_pos_left t (Nat.pos_of_ne_zero nz)
          omega
        rw [zero,Nat.zero_mul,Nat.add_zero] at pos
        rw [val,show b+(w h*t+v t)=(b+v t)+w h*t by omega,pos]
        exact line _ (digit h)
      · have part : S (t+1)=S t := by
          ext i
          simp only [S,mem_filter,mem_univ,true_and]
          have ne : i.val≠t := fun eq=>member (eq ▸ i.property)
          omega
        simpa only [v,part] using ih
  let M := H.sup id+1
  have whole : S M=univ := by
    apply filter_true_of_mem
    intro i _
    exact Nat.lt_succ_of_le (le_sup (f:=id) i.property)
  simpa only [v,whole,b] using all M

private theorem run_start {L h b c i j : ℕ} (nh : 0<h) (hi : i<L) (hj : j<L)
    {A : Finset ℕ} (cap : APFree (L+1) A) (first : ∀ t<L,b+t*h∈A)
    (second : ∀ t<L,c+t*h∈A) (same : b+i*h=c+j*h) : b=c := by
  have order (b c i j : ℕ) (first : ∀ t<L,b+t*h∈A) (second : ∀ t<L,c+t*h∈A)
      (same : b+i*h=c+j*h) (hi : i<L) (ord : j ≤ i) : b=c := by
    by_cases eq : j=i
    · subst j; omega
    have dt : 0 < i-j := by omega
    have diff : c=b+(i-j)*h := by rw [Nat.sub_mul]; have := Nat.mul_le_mul_right h ord; omega
    have last := second (L-(i-j)) (by omega)
    have eq : c+(L-(i-j))*h=b+L*h := by
      rw [diff,add_assoc,←Nat.add_mul]; congr 2; omega
    rw [eq] at last
    have z := cap b h (fun n hn=>by
      by_cases v : n<L
      · exact first n v
      · have : n=L := by omega
        simpa [this] using last)
    omega
  rcases le_total j i with ord | ord
  · exact order b c i j first second same hi ord
  · exact (order c b j i second first same.symm hj ord).symm

private theorem box_runs {L : ℕ} (H : Finset ℕ) (b : ℕ) (h : H) :
    Runs L h.val ((box L H).image (b+·)) := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
  let a := b+∑i∈univ.erase h,w i*i.val
  refine ⟨a,w h,mem_range.mp (Fintype.mem_piFinset.mp hw h),?_,?_⟩
  · unfold a; rw [add_assoc,sum_erase_add _ _ (mem_univ h)]
  · intro j hj
    let u := Function.update w h j
    have mem : u∈Fintype.piFinset (fun _ : H=>range L) := Fintype.mem_piFinset.mpr (fun i=>by
      by_cases eq : i=h
      · subst i; simpa [u] using hj
      · simpa [u,Function.update_of_ne eq] using Fintype.mem_piFinset.mp hw i)
    have rest : (∑i∈univ.erase h,u i*i.val) = ∑i∈univ.erase h,w i*i.val :=
      sum_congr rfl (fun i hm=>by simp [u,Function.update_of_ne (mem_erase.mp hm).1])
    apply mem_image.mpr
    refine ⟨_,mem_image.mpr ⟨u,mem,rfl⟩,?_⟩
    rw [←sum_erase_add _ (fun i=>u i*i.val) (mem_univ h),rest]
    simp [a,u,add_assoc]

private theorem remove_runs {L h : ℕ} (nh : 0<h) (A E : Finset ℕ) (sub : E⊆A)
    (cap : APFree (L+1) A) (ca : Runs L h A) (ce : Runs L h E) :
    Runs L h (A\E) := by
  intro x hx
  obtain ⟨ax,ex⟩ := mem_sdiff.mp hx
  obtain ⟨b,i,hi,xi,run⟩ := ca x ax
  refine ⟨b,i,hi,xi,fun j hj=>mem_sdiff.mpr ⟨run j hj,?_⟩⟩
  intro bad
  obtain ⟨z,t,ht,same,other⟩ := ce _ bad
  have eq := run_start nh hj ht cap run (fun v hv=>sub (other v hv)) same
  apply ex
  simpa [xi,eq] using other i hi

/-- The cap is covered by translates anchored at a finite set of sites.
The enlarged-box injection makes the original translates disjoint. -/
theorem decompose {L : ℕ} (lp : 0<L) (H : Finset ℕ) (sep : Separated L H)
    (A : Finset ℕ) (cap : APFree (L+1) A) (cover : ∀h∈H,Runs L h A) :
    ∃ B : Finset ℕ, A=B+box L H := by
  classical
  induction A using Finset.strongInductionOn
  rename_i A ih
  by_cases ne : A.Nonempty
  · let b := A.min' ne
    let E := (box L H).image (b+·)
    have sub : E⊆A := by
      intro x hx; obtain ⟨y,hy,rfl⟩ := mem_image.mp hx; exact first_box lp H sep ne cover y hy
    have eb : b∈E := mem_image.mpr ⟨0,zero_box lp H,by simp⟩
    have prop : A\E ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun eq=>by
      have no : b∉A\E := fun h=>(mem_sdiff.mp h).2 eb
      apply no
      rw [eq]
      exact sub eb⟩
    obtain ⟨C,rep⟩ := ih _ prop (fun a d hit=>cap a d (fun j hj=> (mem_sdiff.mp (hit j hj)).1))
      (fun h hh=>remove_runs
        (Nat.zero_lt_of_lt (sep ⟨h,hh⟩)) A E sub cap (cover h hh) (box_runs H b ⟨h,hh⟩))
    refine ⟨insert b C,?_⟩
    ext x
    constructor
    · intro hx
      by_cases he : x∈E
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp he
        exact mem_add.mpr ⟨b,mem_insert_self ..,y,hy,rfl⟩
      · have e := rep ▸ (mem_sdiff.mpr ⟨hx,he⟩ : x∈A\E)
        obtain ⟨c,hc,y,hy,eq⟩ := mem_add.mp e
        exact mem_add.mpr ⟨c,mem_insert_of_mem hc,y,hy,eq⟩
    · intro hx
      obtain ⟨c,hc,y,hy,rfl⟩ := mem_add.mp hx
      rcases mem_insert.mp hc with rfl | hc
      · exact sub (mem_image.mpr ⟨y,hy,rfl⟩)
      · have e : c+y∈A\E := rep.symm ▸ mem_add.mpr ⟨c,hc,y,hy,rfl⟩
        exact (mem_sdiff.mp e).1
  · exact ⟨∅,by simp [not_nonempty_iff_eq_empty.mp ne]⟩

private theorem signed_free {L : ℕ} (pos : 2≤L) {A : Finset ℕ} (cap : APFree (L+1) A) :
    Erdos142BoxPacking.Avoids L (↑(A.image (fun x : ℕ=>(x:ℤ))) : Set ℤ) := by
  intro x d walk
  let w (j : ℕ) := (x+j*d).toNat
  have pair (j : ℕ) (hj : j≤L) : w j∈A ∧ (w j:ℤ)=x+j*d := by
    obtain ⟨b,hb,eq⟩ := mem_image.mp (walk j hj)
    change (b:ℤ)=x+(j:ℤ)*d at eq
    simp [w,←eq,hb]
  have h := Erdos142SumsetModel.first_equal (by omega : 2≤L+1) cap w
    (fun j hj=>(pair j (by omega)).1) (fun j hj=>by
      have eq : (w j:ℤ)+w (j+2)=2*w (j+1) := by
        rw [(pair j (by omega)).2,(pair _ (by omega)).2,(pair _ (by omega)).2]
        push_cast; ring
      exact_mod_cast eq)
  have a := (pair 0 (by omega)).2
  have b := (pair 1 (by omega)).2
  rw [h] at a
  simp at a b
  omega

private def eval (H : Finset ℕ) : (H→ℤ) →+ ℤ where
  toFun u := ∑i : H,u i*(i.val:ℤ)
  map_zero' := by simp
  map_add' u v := by simp [add_mul,sum_add_distrib]

/-- The enlarged digit words fit in an interval only one sum of spacings
longer than the original interval. -/
theorem enlarged {L N : ℕ} (pos : 2≤L) (H : Finset ℕ) (nz : ∀h∈H,h≠0)
    (A B : Finset ℕ) (cap : APFree (L+1) A) (fit : A⊆range N) (rep : A=B+box L H) :
    B.card*(L+1)^H.card ≤ N+∑ h∈H,h := by
  classical
  let Z := B.image (fun n : ℕ=>(n:ℤ))
  let X := (↑(A.image (fun n : ℕ=>(n:ℤ))) : Set ℤ)
  have inA (b) (hb : b∈B) (u : H→ℕ) (ok : ∀i,u i<L) :
      b+∑i : H,u i*i.val∈A := by
    rw [rep]
    exact mem_add.mpr ⟨b,hb,_,mem_image.mpr ⟨u,
      Fintype.mem_piFinset.mpr (fun i=>mem_range.mpr (ok i)),rfl⟩,rfl⟩
  have axes (i : H) : eval H (Pi.single i 1)≠0 := by
    simpa [eval,Pi.single_apply,ite_mul] using nz i i.property
  have normal (b : ℤ) (hb : b∈Z) (u : H→ℤ) (inside : Erdos142BoxPacking.Inside L u) :
      b+eval H u∈X := by
    change b∈B.image (fun n : ℕ=>(n:ℤ)) at hb
    obtain ⟨n,hn,eq⟩ : ∃ n : ℕ, n ∈ B ∧ (n:ℤ) = b := mem_image.mp hb
    subst b
    let v := fun i=> (u i).toNat
    refine mem_image.mpr ⟨_,inA n hn v (fun i=>by have := inside i; dsimp [v]; omega),?_⟩
    change ((n+∑i : H,(u i).toNat*i.val:ℕ):ℤ)=(n:ℤ)+∑i : H,u i*i.val
    push_cast
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Int.toNat_of_nonneg (inside i).1]
  let F (z : B × (H→Fin (L+1))) := z.1.val + ∑i : H,(z.2 i).val*i.val
  have inj : Function.Injective F := by
    have packed := Erdos142BoxPacking.injective pos (eval H) axes X (↑Z) (signed_free pos cap) normal
    rintro ⟨b,u⟩ ⟨c,v⟩ eq
    let lift (w : B) : Z := ⟨w.val,mem_image.mpr ⟨w,w.property,rfl⟩⟩
    have e : ((lift b),u)=((lift c),v) := by
      apply packed
      change (b.val:ℤ)+(∑i : H, ((u i).val:ℤ)*i.val)=(c.val:ℤ)+∑i : H, ((v i).val:ℤ)*i.val
      exact_mod_cast eq
    have a := congrArg (fun z : Z × (H→Fin (L+1))=>z.1.val) e
    change (b.val:ℤ)=(c.val:ℤ) at a
    have bc : b=c := Subtype.ext (by exact_mod_cast a)
    have uv := congrArg (fun z : Z × (H→Fin (L+1))=>z.2) e
    exact Prod.ext bc uv
  have bounded (z : B × (H→Fin (L+1))) : F z < N+∑ h∈H,h := by
    let v (i : H) := min (z.2 i).val (L-1)
    have ok (i : H) : v i<L := by dsimp [v]; omega
    have small := mem_range.mp (fit (inA z.1 z.1.property v ok))
    have per (i : H) : (z.2 i).val*i.val≤v i*i.val+i.val := by
      rw [←Nat.succ_mul]
      apply Nat.mul_le_mul_right
      have := (z.2 i).isLt; dsimp [v]; omega
    have total := sum_le_sum (s:=univ) (fun i _=>per i)
    rw [sum_add_distrib] at total
    have eq : (∑ i : H,i.val)=∑h∈H,h := Finset.sum_coe_sort H id
    rw [eq] at total
    dsimp only [F]; omega
  let toFin (z : B × (H→Fin (L+1))) : Fin (N+∑ h∈H,h) := ⟨F z,bounded z⟩
  simpa using Fintype.card_le_of_injective toFin (fun _ _ he=>inj (congrArg Fin.val he))

theorem density {L N : ℕ} (pos : 2≤L) (H : Finset ℕ) (sep : Separated L H)
    (A : Finset ℕ) (fit : A⊆range N) (cap : APFree (L+1) A) (cover : ∀h∈H,Runs L h A) :
    (L+1)^H.card*A.card ≤ L^H.card*(N+∑ h∈H,h) := by
  obtain ⟨B,rep⟩ := decompose (by omega) H sep A cap cover
  have coarse : A.card≤B.card*L^H.card := by
    rw [rep]
    apply card_add_le.trans
    apply Nat.mul_le_mul_left
    exact (card_image_le).trans_eq (by simp)
  have pack := enlarged pos H (fun h hh=>Nat.ne_zero_of_lt (sep ⟨h,hh⟩)) A B cap fit rep
  nlinarith only [Nat.mul_le_mul_left ((L+1)^H.card) coarse,Nat.mul_le_mul_left (L^H.card) pack]

end Erdos142LacunaryRuns
