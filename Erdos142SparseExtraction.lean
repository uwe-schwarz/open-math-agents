import Erdos142HistogramModel
import Erdos142SparseSupersaturation

/-! Extracting an actual cap from a sparse induced progression hypergraph
in terms of the ordinary extremum at its average edge count. -/
namespace Erdos142SparseExtraction
open Finset Erdos142General Erdos142DirectionSupport
open scoped Classical

abbrev Frame (p : ℕ) := ZMod p × ZMod p

def read (p : ℕ) (v : Frame p) (x : ℕ) : ZMod p := v.1*x+v.2

/-- Pairwise-independent sampling. A retained whole progression costs at
most one counted ordered pair of field images. -/
theorem sample {k N p : ℕ} [Fact p.Prime] (hk : 2≤k) (hp : N≤p)
    (B : Finset ℕ) (fit : B⊆range N) (W : Finset (ZMod p)) (pairs : Finset (Frame p))
    (test : ∀ v : Frame p, ∀ a d : ℕ, (∀j<k, read p v (a+j*d)∈W) →
      (read p v a,read p v (a+d))∈pairs) :
    ∃ D⊆B, APFree k D ∧ p*W.card*B.card ≤ p^2*D.card+pairs.card*(progressions k N B).card := by
  classical
  let E := progressions k N B
  let pass (v : Frame p) (t : ℕ×ℕ) := (read p v t.1,read p v (t.1+t.2))∈pairs
  let V (v : Frame p) := B.filter (fun x=>read p v x∈W)
  let K (v : Frame p) := E.filter (pass v)
  let remain (v : Frame p) := V v \ (K v).image Prod.fst
  have subset (v) : remain v⊆B := sdiff_subset.trans (filter_subset ..)
  have cap (v) : APFree k (remain v) := by
    intro a d hit
    by_contra! pos
    have hits (j) (hj : j<k) := mem_sdiff.mp (hit j hj)
    have aD : a∈remain v := by simpa using hit 0 (by omega)
    have adD : a+d∈remain v := by simpa using hit 1 (by omega)
    have aN := mem_range.mp (fit (subset v aD))
    have adN := mem_range.mp (fit (subset v adD))
    have e : (a,d)∈E := mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr aN,
      mem_range.mpr (by omega)⟩,by omega,fun j hj=>subset v (hit j (mem_range.mp hj))⟩
    have paired := test v a d (fun j hj=>(mem_filter.mp (hits j hj).1).2)
    exact (mem_sdiff.mp aD).2 (mem_image.mpr ⟨(a,d),mem_filter.mpr ⟨e,paired⟩,rfl⟩)
  have single (x : ℕ) : (univ.filter (fun v : Frame p=>read p v x∈W)).card=p*W.card := by
    rw [card_filter,Fintype.sum_prod_type]
    have row (a : ZMod p) : (∑b : ZMod p, if a*x+b∈W then 1 else 0 : ℕ)=W.card := by
      have z := Equiv.sum_comp (Equiv.addLeft (a*x)) (fun z:ZMod p=>if z∈W then (1:ℕ) else 0)
      calc
        _ = ∑z : ZMod p,if z∈W then (1:ℕ) else 0 := z
        _ = _ := by simp
    change (∑a : ZMod p, ∑b : ZMod p, if a*x+b∈W then 1 else 0)=_
    simp [row,ZMod.card]
  have double (t : ℕ×ℕ) (ht : t∈E) : (univ.filter (fun v : Frame p=>pass v t)).card=pairs.card := by
    obtain ⟨_,hd,terms⟩ := mem_filter.mp ht
    have hs (j) (hj : j<k) := mem_range.mp (fit (terms j (mem_range.mpr hj)))
    have ha : t.1<N := by simpa using hs 0 (by omega)
    have had : t.1+t.2<N := by simpa using hs 1 (by omega)
    have ne : (t.1:ZMod p)≠((t.1+t.2:ℕ):ZMod p) := by
      intro z
      have zz := congrArg ZMod.val z
      simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (ha.trans_le hp),Nat.mod_eq_of_lt (had.trans_le hp)] at zz
      omega
    let F := Erdos142HistogramModel.evaluate _ _ ne
    have z := Equiv.sum_comp F (fun f : Frame p=>if f∈pairs then (1:ℕ) else 0)
    rw [card_filter]
    change (∑v : Frame p, if F v∈pairs then 1 else 0)=_
    simpa only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] using z
  have hits : (∑v : Frame p,(V v).card) = B.card*(p*W.card) := by
    rw [Erdos142HistogramModel.flip]
    simp only [single,sum_const,nsmul_eq_mul,Nat.cast_id]
  have misses : (∑v : Frame p,(K v).card)=E.card*pairs.card := by
    rw [Erdos142HistogramModel.flip]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_congr rfl (fun t ht=>double t ht)
  obtain ⟨v,_,best⟩ := (univ : Finset (Frame p)).exists_max_image (fun v=>(remain v).card) univ_nonempty
  have per (u : Frame p) : (V u).card≤(remain v).card+(K u).card := by
    have lost := card_le_card_sdiff_add_card (s:=V u) (t:=(K u).image Prod.fst)
    have count := card_image_le (s:=K u) (f:=Prod.fst)
    change (V u).card≤(remain u).card+_ at lost
    exact lost.trans (Nat.add_le_add (best u (mem_univ _)) count)
  have total := sum_le_sum (s:=(univ : Finset (Frame p))) (fun u _=>per u)
  rw [hits,sum_add_distrib,misses,sum_const,card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul] at total
  refine ⟨remain v,subset v,cap v,?_⟩
  simpa only [sq,mul_comm (B.card),mul_comm (E.card),Nat.cast_id] using total

private def code (s : ℕ) (t : ℕ×ℕ) := 4*s*t.1+t.2
private def cell (p s j : ℕ) : Finset (ZMod p) :=
  (range s).image (fun t : ℕ=>((code s (j,t):ℕ):ZMod p))
private def mask (p s : ℕ) (S : Finset ℕ) : Finset (ZMod p) :=
  (S ×ˢ range s).image (fun t=>((code s t:ℕ):ZMod p))
private def same (p s : ℕ) (S : Finset ℕ) :=
  S.biUnion (fun j => (cell p s j) ×ˢ (cell p s j))

private theorem small {s m : ℕ} {t : ℕ×ℕ} (hs : 0< s) (hi : t.1< m) (hl : t.2< s) :
    code s t < 4*s*m := by
  have z := Nat.mul_le_mul_left (4*s) (show t.1+1≤ m from hi)
  rw [Nat.mul_add_one] at z
  change 4*s*t.1+t.2<_
  omega

private theorem guard {k p s m : ℕ} [Fact p.Prime] (hk : 2≤k) (hs : 0< s)
    (room : 8*s*m≤p) (S : Finset ℕ) (fit : S⊆range m) (free : APFree k S)
    (v : Frame p) (a d : ℕ) (hits : ∀j<k,read p v (a+j*d)∈mask p s S) :
    (read p v a,read p v (a+d))∈same p s S := by
  classical
  have pre (j : ℕ) : ∃t : ℕ×ℕ, j<k → t∈S ×ˢ range s ∧
      ((code s t:ℕ):ZMod p)=read p v (a+j*d) := by
    by_cases hj : j<k
    · obtain ⟨t,ht,eqn⟩ := mem_image.mp (hits j hj)
      exact ⟨t,fun _=>⟨ht,eqn⟩⟩
    · exact ⟨(0,0),fun h=>(hj h).elim⟩
  choose t terms using pre
  have site (j) (hj : j<k) := mem_product.mp (terms j hj).1
  have bound (j) (hj : j<k) : code s (t j)<4*s*m :=
    small hs (mem_range.mp (fit (site j hj).1)) (mem_range.mp (site j hj).2)
  have mid (j) (hj : j+2<k) : (t j).1+(t (j+2)).1=2*(t (j+1)).1 := by
    have eqz : ((code s (t j)+code s (t (j+2)):ℕ):ZMod p)=((2*code s (t (j+1)):ℕ):ZMod p) := by
      push_cast
      rw [(terms j (by omega)).2,(terms (j+2) hj).2,(terms (j+1) (by omega)).2]
      dsimp [read]
      push_cast; ring
    have b0 := bound j (by omega)
    have b1 := bound (j+1) (by omega)
    have b2 := bound (j+2) hj
    have room' : 2*(4*s*m)≤p := by nlinarith
    have e := congrArg ZMod.val eqz
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (show code s (t j)+code s (t (j+2))<p by omega),
      Nat.mod_eq_of_lt (show 2*code s (t (j+1))<p by omega)] at e
    have l0 := mem_range.mp (site j (by omega)).2
    have l1 := mem_range.mp (site (j+1) (by omega)).2
    have l2 := mem_range.mp (site (j+2) hj).2
    have rewritten : 4*s*((t j).1+(t (j+2)).1)+((t j).2+(t (j+2)).2)=
        4*s*(2*(t (j+1)).1)+2*(t (j+1)).2 := by
      dsimp only [code] at e
      nlinarith only [e]
    have q := congrArg (·/(4*s)) rewritten
    simpa only [Nat.mul_add_div (by omega : 0<4*s),Nat.div_eq_of_lt
      (show (t j).2+(t (j+2)).2<4*s by omega),Nat.div_eq_of_lt
      (show 2*(t (j+1)).2<4*s by omega),Nat.add_zero] using q
  have fixed := Erdos142SumsetModel.first_equal hk free (fun j=>(t j).1) (fun j hj=>(site j hj).1) mid
  have c0 := (terms 0 (by omega)).2
  have c1 := (terms 1 (by omega)).2
  simp only [zero_mul,add_zero] at c0
  simp only [one_mul] at c1
  apply mem_biUnion.mpr
  refine ⟨(t 0).1,(site 0 (by omega)).1,mem_product.mpr ⟨?_,?_⟩⟩
  · exact mem_image.mpr ⟨(t 0).2,(site 0 (by omega)).2,c0⟩
  · rw [fixed]
    exact mem_image.mpr ⟨(t 1).2,(site 1 (by omega)).2,c1⟩

/-- An average of at most m progressions per site permits a genuine cap
at a fixed fraction of the ordinary m-site extremal density. -/
theorem extract {k N m : ℕ} (hk : 2≤k) (hm : 0< m) (B : Finset ℕ) (fit : B⊆range N)
    (budget : (progressions k N B).card ≤ m*B.card) :
    ∃D⊆B, APFree k D ∧ 7*B.card*r k m≤128*m*D.card := by
  classical
  obtain ⟨p,high,pp⟩ := Nat.exists_infinite_primes (max N (16*m))
  let _ : Fact p.Prime := ⟨pp⟩
  have hN : N≤p := (le_max_left ..).trans high
  have large : 16*m≤p := (le_max_right ..).trans high
  let s := p/(8*m)
  have hs : 0< s := Nat.div_pos (by omega : 8*m≤p) (by omega)
  have room : 8*s*m≤p := by
    have z := Nat.mul_div_le p (8*m)
    change 8*(p/(8*m))*m≤p
    nlinarith only [z]
  have lower : p≤16*s*m := by
    have z := Nat.div_add_mod p (8*m)
    have rem := Nat.mod_lt p (by omega : 0<8*m)
    have z' : 8*m≤(8*m)*s := Nat.le_mul_of_pos_right _ hs
    dsimp only [s] at z' ⊢
    nlinarith only [z,rem,z']
  obtain ⟨S,sub,free,sz⟩ := r_spec (by omega : 0<k) m
  have maskcard : (mask p s S).card=S.card*s := by
    have inj : Set.InjOn (fun t : ℕ×ℕ=>((code s t:ℕ):ZMod p)) ↑(S ×ˢ range s) := by
      intro t ht w hw eqn
      have st := mem_product.mp ht
      have sw := mem_product.mp hw
      have bt := small hs (mem_range.mp (sub st.1)) (mem_range.mp st.2)
      have bw := small hs (mem_range.mp (sub sw.1)) (mem_range.mp sw.2)
      have room' : 4*s*m≤p := by nlinarith
      have e := congrArg ZMod.val eqn
      simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (bt.trans_le room'),Nat.mod_eq_of_lt (bw.trans_le room')] at e
      change 4*s*t.1+t.2=4*s*w.1+w.2 at e
      have tlo := mem_range.mp st.2
      have wlo := mem_range.mp sw.2
      have q := congrArg (·/(4*s)) e
      simp only [Nat.mul_add_div (by omega : 0<4*s),Nat.div_eq_of_lt (show t.2<4*s by omega),
        Nat.div_eq_of_lt (show w.2<4*s by omega),Nat.add_zero] at q
      exact Prod.ext q (by rw [q] at e; omega)
    simp only [mask,card_image_of_injOn inj,card_product,card_range]
  have paircard : (same p s S).card≤S.card*(s*s) := calc
    _ ≤ ∑j∈S,((cell p s j) ×ˢ (cell p s j)).card := card_biUnion_le
    _ ≤ ∑_j∈S, s*s := sum_le_sum (by
      intro j _
      have b : (cell p s j).card≤ s := card_image_le.trans (card_range s).le
      rw [card_product]; exact Nat.mul_le_mul b b)
    _ = _ := by simp
  obtain ⟨D,hD,df,count⟩ := sample hk hN B fit _ _ (guard hk hs room S sub free)
  rw [maskcard,sz] at count
  rw [sz] at paircard
  have cost := Nat.mul_le_mul paircard budget
  let U := B.card*r k m
  have mid : p*s*U≤p^2*D.card+(s*m)*s*U := by
    dsimp [U]
    nlinarith only [count,cost]
  have gap : 8*(s*m)≤p := by nlinarith only [room]
  have pay := Nat.mul_le_mul_right (s*U) gap
  have p1 : 7*(p*s*U)≤8*(p^2*D.card) := by nlinarith only [mid,pay]
  have p2 : 7*s*U≤8*p*D.card := by
    apply Nat.le_of_mul_le_mul_left _ pp.pos
    nlinarith only [p1]
  have p3 := Nat.mul_le_mul_right (8*D.card) lower
  refine ⟨D,hD,df,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hs
  dsimp only [U] at p2
  nlinarith only [p2,p3]

end Erdos142SparseExtraction
