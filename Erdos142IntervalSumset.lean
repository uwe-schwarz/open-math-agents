import Erdos142CyclicSumset

/-! # The sumset of an interval maximizer

Keep the two guarded translates, then crop their union from both ends.
Across all shifts each source point incurs exactly N+1 boundary incidences. -/

namespace Erdos142IntervalSumset
open Finset Erdos142General Erdos142CyclicSumset
open scoped Classical Pointwise

def Free (k : ℕ) (S : Finset ℤ) : Prop :=
  ∀a : ℤ, ∀h : ℕ, (∀j<k, a+((j*h:ℕ):ℤ)∈S) → h=0

theorem of_nat {k : ℕ} (hk : 0<k) {A : Finset ℕ} (free : APFree k A) :
    Free k (A.image (fun n : ℕ => (n:ℤ))) := by
  intro a h sites
  obtain ⟨n,hn,eq⟩ := mem_image.mp (by simpa using sites 0 hk : a∈_)
  apply free n h
  intro j hj
  obtain ⟨m,hm,he⟩ := mem_image.mp (sites j hj)
  convert hm using 1
  omega

theorem window {k N : ℕ} (S : Finset ℤ) (free : Free k S) (o : ℤ) :
    (S.filter (fun z => o≤z ∧ z<o+(N:ℤ))).card≤r k N := by
  classical
  let K := S.filter (fun z => o≤z ∧ z<o+(N:ℤ))
  let read (z : ℤ) := (z-o).toNat
  have decode (z : ℤ) (hz : z∈K) : o+(read z:ℤ)=z := by
    have := (mem_filter.mp hz).2.1
    dsimp [read]
    omega
  have ins : K.image read⊆range N := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    have upper := (mem_filter.mp hz).2.2
    have := decode z hz
    apply mem_range.mpr
    omega
  have good : APFree k (K.image read) := by
    intro a h sites
    apply free (o+a) h
    intro j hj
    obtain ⟨z,hz,he⟩ := mem_image.mp (sites j hj)
    have eq := decode z hz
    rw [he,Nat.cast_add] at eq
    rw [add_assoc,eq]
    exact (mem_filter.mp hz).1
  have estimate := le_r ins good
  rwa [card_image_of_injOn (fun x hx y hy eq => (decode x hx).symm.trans (by rw [eq,decode y hy]))] at estimate

private theorem crop {k N h : ℕ} (hk : 3≤k) (S : Finset ℤ)
    (fit : ∀y∈S, 0≤y ∧ y<N) (free : Free k S) :
    4*S.card ≤ 2*r k N + (S.filter (fun y => y<(h:ℤ))).card + (S.filter (fun y => (N:ℤ)≤y+(h:ℤ))).card +
      2*∑y∈S,(hit S y h + hit S y ((h:ℤ)+h)) := by
  classical
  obtain ⟨E,Esub,F,Fsub,dis,path,num⟩ := sheets S (h:ℤ)
  let T := F.image (·+(h:ℤ))
  let C := E∪T
  have card : C.card=E.card+F.card := by
    rw [show C=E∪F.image (·+(h:ℤ)) from rfl,card_union_of_disjoint dis,card_image_of_injective _ (add_left_injective _)]
  have good : Free k C := by
    intro a d sites
    obtain e|f := path k hk (fun j => a+((j*d:ℕ):ℤ)) sites (by intro j _; push_cast; ring)
    · exact free a d (fun j hj => Esub (e j hj))
    · apply free (a-h) d
      intro j hj
      obtain ⟨v,hv,eq⟩ := mem_image.mp (f j hj)
      apply Fsub
      convert hv using 1
      omega
  have bounds (z : ℤ) (hz : z∈C) : 0≤z ∧ z<(N:ℤ)+h := by
    obtain he|hf := mem_union.mp hz
    · have := fit z (Esub he); omega
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
      have := fit v (Fsub hv); omega
  have above : C.filter (fun z => ¬(0≤z ∧ z<0+(N:ℤ))) ⊆
      (S.filter (fun y => (N:ℤ)≤y+(h:ℤ))).image (·+(h:ℤ)) := by
    intro z hz
    obtain ⟨hz,cut⟩ := mem_filter.mp hz
    have full := bounds z hz
    obtain he|hf := mem_union.mp hz
    · have := fit z (Esub he)
      omega
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨Fsub hv,by omega⟩,rfl⟩
  have below : C.filter (fun z => ¬((h:ℤ)≤z ∧ z<(h:ℤ)+(N:ℤ))) ⊆ S.filter (fun y => y<(h:ℤ)) := by
    intro z hz
    obtain ⟨hz,cut⟩ := mem_filter.mp hz
    have full := bounds z hz
    obtain he|hf := mem_union.mp hz
    · exact mem_filter.mpr ⟨Esub he,by omega⟩
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
      have := fit v (Fsub hv)
      omega
  have l := window (N:=N) C good 0
  have r := window (N:=N) C good h
  have c₁ := card_filter_add_card_filter_not (s:=C) (fun z => 0≤z ∧ z<0+(N:ℤ))
  have c₂ := card_filter_add_card_filter_not (s:=C) (fun z => (h:ℤ)≤z ∧ z<(h:ℤ)+(N:ℤ))
  have o₁ := card_le_card above
  have o₂ := card_le_card below
  rw [card_image_of_injective _ (add_left_injective _)] at o₁
  omega

theorem signed_mark_sum (B : Finset ℤ) (y : ℤ) (I : Finset ℕ) (pos : ∀s∈I,0<s)
    (m : ℤ) (hm : 0<m) : (∑s∈I,((if y+m*(s:ℤ)∈B then 1 else (0:ℕ))+(if y-m*(s:ℤ)∈B then 1 else 0)))≤B.card := by
  classical
  let plus (s : ℕ) := y+m*(s:ℤ)
  let minus (s : ℕ) := y-m*(s:ℤ)
  let E := I.filter (fun s => plus s∈B)
  let F := I.filter (fun s => minus s∈B)
  have one : Function.Injective plus := by
    intro x z eq
    dsimp [plus] at eq
    have h := mul_left_cancel₀ hm.ne' (add_left_cancel eq)
    exact_mod_cast h
  have two : Function.Injective minus := by
    intro x z eq
    dsimp [minus] at eq
    have h := mul_left_cancel₀ hm.ne' (sub_right_inj.mp eq)
    exact_mod_cast h
  have sep : Disjoint (E.image plus) (F.image minus) := by
    apply disjoint_left.mpr
    intro v he hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨z,hz,eq⟩ := mem_image.mp hf
    have a := pos x (mem_filter.mp hx).1
    have b := pos z (mem_filter.mp hz).1
    dsimp [minus,plus] at eq
    nlinarith [mul_pos hm (show 0<(x:ℤ) by exact_mod_cast a),mul_pos hm (show 0<(z:ℤ) by exact_mod_cast b)]
  have sub : (E.image plus)∪(F.image minus) ⊆ B := by
    intro v hv
    obtain e|f := mem_union.mp hv
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp e
      exact (mem_filter.mp hs).2
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp f
      exact (mem_filter.mp hs).2
  have h := card_le_card sub
  rw [card_union_of_disjoint sep,card_image_of_injective _ one,card_image_of_injective _ two] at h
  simpa only [sum_add_distrib,sum_boole,Nat.cast_id,E,F,plus,minus] using h

theorem edge_sum {N : ℕ} (S : Finset ℤ) (fit : ∀y∈S,0≤y ∧ y<N) :
    (∑h∈Icc 1 N, ((S.filter (fun y => y<(h:ℤ))).card +
      (S.filter (fun y => (N:ℤ)≤y+(h:ℤ))).card))=(N+1)*S.card := by
  classical
  let I := Icc 1 N
  have row (y : ℤ) (hy : y∈S) :
      (∑h∈I, ((if y<(h:ℤ) then 1 else (0:ℕ))+(if (N:ℤ)≤y+(h:ℤ) then 1 else 0)))=N+1 := by
    have bounds := fit y hy
    have left : I.filter (fun h : ℕ => y<(h:ℤ)) = Icc (y.toNat+1) N := by
      ext h; simp only [I,mem_filter,mem_Icc]; omega
    have right : I.filter (fun h : ℕ => (N:ℤ)≤y+(h:ℤ)) = Icc (N-y.toNat) N := by
      ext h; simp only [I,mem_filter,mem_Icc]; omega
    rw [sum_add_distrib,sum_boole,sum_boole,left,right,Nat.card_Icc,Nat.card_Icc]
    simp only [Nat.cast_id]
    omega
  calc
    _ = ∑h∈I,∑y∈S, ((if y<(h:ℤ) then 1 else (0:ℕ))+(if (N:ℤ)≤y+(h:ℤ) then 1 else 0)) := by
      simp [I,sum_add_distrib,sum_boole]
    _ = ∑_∈S,(N+1) := by rw [sum_comm]; exact sum_congr rfl (fun y hy => row y hy)
    _ = _ := by simp [mul_comm]

/-- Both endpoint crops give a lower bound on the ordinary sumset for
every interval cap, with explicit dependence on its shortfall from maximum. -/
theorem stability {k N : ℕ} (hk : 3≤k) (A : Finset ℕ) (fit : A⊆range N) (free : APFree k A) :
    4*N*A.card ≤ 2*N*r k N + (N+1)*A.card + 4*A.card*(A+A).card := by
  classical
  let S := A.image (fun n : ℕ => (n:ℤ))
  have ins (y : ℤ) (hy : y∈S) : 0≤y ∧ y<N := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    have := mem_range.mp (fit hn)
    omega
  have cnt : S.card=A.card := card_image_of_injective _ Nat.cast_injective
  have add : S+S=(A+A).image (fun n : ℕ => (n:ℤ)) := by
    ext z
    constructor
    · intro h
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨a+b,mem_add.mpr ⟨a,ha,b,hb,rfl⟩,by simp⟩
    · intro h
      obtain ⟨n,hn,rfl⟩ := mem_image.mp h
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hn
      exact mem_add.mpr ⟨_,mem_image.mpr ⟨_,ha,rfl⟩,_,mem_image.mpr ⟨_,hb,rfl⟩,by simp⟩
  have sc : (S+S).card=(A+A).card := by rw [add,card_image_of_injective _ Nat.cast_injective]
  let I := Icc 1 N
  have ic : I.card=N := by simp [I]
  have row (y : ℤ) : (∑h∈I,(hit S y h + hit S y ((h:ℤ)+h))) ≤ 2*(S+S).card := by
    have pos (s : ℕ) (hs : s∈I) : 0<s := (mem_Icc.mp hs).1
    have a := signed_mark_sum (S+S) (y+y) I pos 1 (by decide)
    have b := signed_mark_sum (S+S) (y+y) I pos 2 (by decide)
    simp only [one_mul] at a
    simp only [two_mul] at b
    rw [sum_add_distrib]
    unfold hit
    omega
  have count : (∑h∈I,∑y∈S,(hit S y h+hit S y ((h:ℤ)+h)))≤2*S.card*(S+S).card := by
    rw [sum_comm]
    calc
      _ ≤ ∑_∈S, 2*(S+S).card := sum_le_sum (fun y _ => row y)
      _ = _ := by simp; ring
  have per (h : ℕ) : 4*S.card≤2*r k N+
      ((S.filter (fun y => y<(h:ℤ))).card + (S.filter (fun y => (N:ℤ)≤y+(h:ℤ))).card)+
      2*∑y∈S,(hit S y h+hit S y ((h:ℤ)+h)) := by
    simpa only [add_assoc] using crop (h:=h) hk S ins (of_nat (by omega) free)
  have bound := sum_le_sum (s:=I) (fun h _ => per h)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,ic,←mul_sum,Nat.cast_id] at bound
  have edge := edge_sum S ins
  rw [sum_add_distrib] at edge
  change (∑h∈I,_) + (∑h∈I,_) = _ at edge
  have twice := Nat.mul_le_mul_left 2 count
  simp only [sum_add_distrib] at twice
  rw [cnt,sc] at twice
  rw [cnt] at edge bound
  nlinarith only [edge,bound,twice]

/-- In particular every exact interval maximizer has sumset size at least (N−1)/4. -/
theorem quarter {k N : ℕ} (hk : 3≤k) (A : Finset ℕ) (fit : A⊆range N)
    (free : APFree k A) (maximal : A.card=r k N) : N-1≤4*(A+A).card := by
  by_cases hN : N≤1
  · omega
  have single : ({0}:Finset ℕ)⊆range N := by simpa using (show 0<N by omega)
  have sf : APFree k ({0}:Finset ℕ) := by
    intro a h sites
    have x := sites 0 (by omega)
    have y := sites 1 (by omega)
    simp at x y
    omega
  have hcard := le_r single sf
  rw [←maximal] at hcard
  have hkpos : 0<A.card := by simpa using hcard
  have b := stability hk A fit free
  rw [←maximal] at b
  apply Nat.le_of_mul_le_mul_left (c:=A.card) _ hkpos
  have eq : N-1+1=N := by omega
  nlinarith only [b,congrArg (fun v : ℕ => v*A.card) eq]

end Erdos142IntervalSumset
