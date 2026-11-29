import Erdos142PrimeDilation
import Erdos142SingleDilation
import Erdos142JumpDoubling

/-! # Packing distinct progression lengths into residue classes

The common difference selects an orbit of residue classes. One sufficiently
short cap in each such orbit blocks the progression when it returns there.
-/

namespace Erdos142MixedLengths
open Finset Erdos142General

private theorem hit {e t : ℕ} (ht : 0<t) (co : e.Coprime t) (u v : ℕ) :
    ∃ j<t, u+j*e ≡ v [MOD t] := by
  let : NeZero t := ⟨ht.ne'⟩
  let z := ZMod.unitOfCoprime e co
  let j : ZMod t := (v-u)*↑(z⁻¹)
  refine ⟨j.val,j.val_lt,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val,←ZMod.coe_unitOfCoprime e co]
  change (u : ZMod t)+(v-u)*↑(z⁻¹)*↑z=v
  simp [mul_assoc]

/-- In every orbit of length t modulo m, at least one row holds a cap for
progressions of length at most floor(k/t). -/
theorem rows {k m : ℕ} (hm : 0<m) (len : ℕ → ℕ) (pos : ∀b, 0<len b)
    (guard : ∀ g t, 0<g → 0<t → g*t=m → ∀ c<g, ∃ b<m, b%g=c ∧ len b*t≤k)
    (N : ℕ) : ∑b ∈ range m, r (len b) N ≤ r k (m*N) := by
  classical
  choose B hs hf hsz using fun b => r_spec (pos b) N
  let row (b : ℕ) := (B b).image (fun y => b+m*y)
  let S := (range m).biUnion row
  have recover {b x : ℕ} (hb : b<m) (hx : x∈row b) : x%m=b ∧ x/m∈B b := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    simpa [Nat.mod_eq_of_lt hb,Nat.div_eq_of_lt hb,Nat.add_mul_div_left _ _ hm] using hy
  have site {x : ℕ} (hx : x∈S) : x<m*N ∧ x/m∈B (x%m) := by
    obtain ⟨b,hb,hit⟩ := mem_biUnion.mp hx
    have bl := mem_range.mp hb
    have h := recover bl hit
    refine ⟨?_,h.1.symm ▸ h.2⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hit
    have yl := mem_range.mp (hs b hy)
    have u := Nat.mul_le_mul_left m (show y+1≤N by omega)
    rw [Nat.mul_succ] at u
    omega
  have card : S.card=∑b∈range m,r (len b) N := by
    change ((range m).biUnion row).card=_
    rw [card_biUnion]
    · apply sum_congr rfl
      intro b _
      rw [←hsz b]
      exact card_image_of_injective _ (fun _ _ eq => Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel eq))
    · intro b hb c hc ne
      apply disjoint_left.mpr
      intro x hbx hcx
      exact ne ((recover (mem_range.mp hb) hbx).1.symm.trans (recover (mem_range.mp hc) hcx).1)
  rw [←card]
  apply le_r (fun _ hx => mem_range.mpr (site hx).1)
  intro a d terms
  let g := d.gcd m
  let t := m/g
  let e := d/g
  have gp : 0<g := Nat.gcd_pos_of_pos_right d hm
  have gt : g*t=m := Nat.mul_div_cancel' (Nat.gcd_dvd_right d m)
  have ge : g*e=d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)
  have tp : 0<t := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right d m)) gp
  obtain ⟨b,bm,bc,count⟩ := guard g t gp tp gt (a%g) (Nat.mod_lt _ gp)
  obtain ⟨j,jt,jh⟩ := hit tp (Nat.coprime_div_gcd_div_gcd gp) (a/g) (b/g)
  have congr := (jh.mul_left' g).add_left (a%g)
  have lhs : a%g+g*(a/g+j*e)=a+j*d := by rw [Nat.mul_add,←Nat.add_assoc,Nat.mod_add_div,←ge]; ring
  have rhs : a%g+g*(b/g)=b := by rw [←bc,Nat.mod_add_div]
  rw [lhs,rhs,gt] at congr
  have first : (a+j*d)%m=b := Eq.trans congr (Nat.mod_eq_of_lt bm)
  let y := (a+j*d)/m
  have base : b+m*y=a+j*d := by rw [←first]; exact Nat.mod_add_div .. 
  have zero := hf b y e (by
    intro i hi
    have im := Nat.mul_le_mul_right t (show i+1≤len b by omega)
    rw [Nat.succ_mul] at im
    have h := (site (terms (j+i*t) (by omega))).2
    have rewrite : a+(j+i*t)*d = b+m*(y+i*e) := by
      calc a+(j+i*t)*d = (a+j*d)+i*(t*d) := by ring
           _ = (b+m*y)+i*(m*e) := by rw [base,←ge,←gt]; ring
           _ = b+m*(y+i*e) := by ring
    rw [rewrite,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt bm,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bm] at h
    exact h)
  rw [←ge,zero,Nat.mul_zero]

/-- Largest possible orbit length for which row b is a least representative.
Only divisors of the modulus enter the calculation. -/
def longestOrbit (m b : ℕ) : ℕ :=
  ((range (m+1)).filter (fun t => t∣m ∧ (b+1)*t≤m)).sup id

/-- The explicit row lengths need the entire divisor list of m, without a
factorization or a primality hypothesis. -/
theorem composite {k m : ℕ} (hm : 0<m) (mk : m≤k) (N : ℕ) :
    (∑b∈range m,r (max 1 (k/longestOrbit m b)) N) ≤ r k (m*N) := by
  apply rows hm _ (fun b => (by omega : 0 < max 1 (k / longestOrbit m b)))
  intro g t gp tp eq c cg
  have cm : c<m := lt_of_lt_of_le cg (Nat.le_of_dvd hm ⟨t,eq.symm⟩)
  refine ⟨c,cm,Nat.mod_eq_of_lt cg,?_⟩
  have tdm : t∣m := ⟨g,by rw [←eq,Nat.mul_comm]⟩
  have tm := Nat.le_of_dvd hm tdm
  have ct : (c+1)*t≤m := eq ▸ Nat.mul_le_mul_right t (show c+1≤g by omega)
  have ts : t≤longestOrbit m c :=
    le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (by omega : t<m+1),tdm,ct⟩)
  have st : longestOrbit m c≤m := by
    apply Finset.sup_le
    intro a ha
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1)
  have sp := tp.trans_le ts
  have one := Nat.div_pos (st.trans mk) sp
  rw [max_eq_right one]
  exact (Nat.mul_le_mul_left _ ts).trans (Nat.div_mul_le_self ..)

/-- An elementary lower bound depending on just the row quantile. -/
theorem average {k m : ℕ} (hm : 0<m) (mk : m≤k) (N : ℕ) :
    (∑b∈range m,r (k*(b+1)/m) N) ≤ r k (m*N) := by
  apply rows hm _ (fun b => Nat.div_pos
    (mk.trans (Nat.le_mul_of_pos_right k (Nat.succ_pos b))) hm)
  intro g t gp tp eq c cg
  have cm := cg.trans_le (Nat.le_of_dvd hm (show g∣m from ⟨t,eq.symm⟩))
  refine ⟨c,cm,Nat.mod_eq_of_lt cg,?_⟩
  apply Nat.le_of_mul_le_mul_left _ gp
  calc g*(k*(c+1)/m*t) = k*(c+1)/m*m := by rw [←eq]; ring
       _ ≤ k*(c+1) := Nat.div_mul_le_self .. 
       _ ≤ k*g := Nat.mul_le_mul_left k (by omega)
       _ = g*k := Nat.mul_comm ..

/-- Each ordinary residue row has the full allowed progression length,
apart from one row with allowed length floor(k/p). -/
theorem prime {k p : ℕ} (hp : p.Prime) (pk : p≤k) (N : ℕ) :
    (p-1)*r k N+r (k/p) N ≤ r k (p*N) := by
  let len := fun b : ℕ => if b=0 then k/p else k
  have small := Nat.div_pos pk hp.pos
  have pos (b) : 0<len b := by dsimp [len]; split <;> first | exact small | exact hp.pos.trans_le pk
  have guard (g t : ℕ) (hg : 0<g) (ht : 0<t) (equal : g*t=p)
      (c : ℕ) (hc : c<g) : ∃b<p, b%g=c ∧ len b*t≤k := by
    rcases hp.eq_one_or_self_of_dvd g ⟨t,equal.symm⟩ with gu|gu
    · subst g
      have eq : t=p := by simpa using equal
      have cz : c=0 := by omega
      exact ⟨0,hp.pos,by simp [cz],by simpa [len,eq] using Nat.div_mul_le_self k p⟩
    · subst g
      have tu : t=1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using equal)
      refine ⟨c,hc,Nat.mod_eq_of_lt hc,?_⟩
      dsimp [len]; split <;> simp [tu,Nat.div_le_self]
  have bound := rows hp.pos len pos guard N
  have eq := add_sum_erase (range p) (fun b => r (len b) N) (mem_range.mpr hp.pos)
  have rest : ∑ b∈(range p).erase 0, r (len b) N = (p-1)*r k N := by
    calc _ = ∑ _b∈(range p).erase 0, r k N := sum_congr rfl (fun b hb => by simp [len,(mem_erase.mp hb).1])
         _ = _ := by simp [mem_range.mpr hp.pos]
  rw [←eq,rest] at bound
  simpa [len,Nat.add_comm] using bound

/-- The long interval may use a shorter forbidden length when the gap
and width limit the number of terms available in the appended interval. -/
theorem append {k j : ℕ} (jk : j<k) (N u g : ℕ) (width : u≤j*(g+1)) :
    r (k-j) N+r k u≤r k (N+g+u) := by
  obtain ⟨A,subA,freeA,cardA⟩ := r_spec (k:=k-j) (by omega) N
  obtain ⟨B,subB,freeB,cardB⟩ := r_spec (k:=k) (by omega) u
  let T := B.image (fun y => N+g+y)
  have low {x} (hx : x∈A) : x<N := mem_range.mp (subA hx)
  have high {x} (hx : x∈T) : N+g≤x ∧ x<N+g+u := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (subB hy)
    omega
  have dis : Disjoint A T := disjoint_left.mpr (fun _ a b => by have := low a; have := high b; omega)
  have size : T.card=r k u := (card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)).trans cardB
  rw [←cardA,←size,←card_union_of_disjoint dis]
  apply le_r
  · intro x hx
    rcases mem_union.mp hx with l|h
    · exact mem_range.mpr ((low l).trans_le (by omega))
    · exact mem_range.mpr (high h).2
  · intro a d terms
    by_cases right : N+g≤a
    · apply freeB (a-(N+g)) d
      intro i hi
      rcases mem_union.mp (terms i hi) with lo|hb
      · have := low lo; omega
      · obtain ⟨y,hy,e⟩ := mem_image.mp hb
        rwa [show a-(N+g)+i*d=y by omega]
    · have start : a∈A := by
        rcases mem_union.mp (terms 0 (by omega)) with lo|hi
        · simpa using lo
        · have hh := (high hi).1; simp at hh; omega
      apply freeA a d
      intro i il
      by_cases small : d≤g
      · induction i with
        | zero => simpa using start
        | succ i ih =>
          have hl := low (ih (by omega))
          rcases mem_union.mp (terms (i+1) (by omega)) with h|h
          · exact h
          · have hh := (high h).1; rw [Nat.succ_mul] at hh; omega
      · rcases mem_union.mp (terms i (by omega)) with h|h
        · exact h
        · have big := (high h).1
          have step := width.trans (Nat.mul_le_mul_left j (show g+1≤d by omega))
          rcases mem_union.mp (terms (i+j) (by omega)) with z|z
          · have last := low z; rw [Nat.add_mul] at last; omega
          · have last := (high z).2; rw [Nat.add_mul] at last; omega

theorem adjacent {k : ℕ} (hk : 2≤k) (N u : ℕ) :
    r (k-1) N+r k u≤r k (N+(u-1)+u) :=
  append (by omega) N u (u-1) (by omega)

/-- A small spatial gain or an adjacent-length gain must occur. The finite
statement allows choosing the shorter comparison interval by rounding up. -/
theorem growth_or_length_gap {k N u q : ℕ} (hk : 2≤k) (cover : N≤q*u) :
    q*r (k-1) N+r k N ≤ q*r k (N+(u-1)+u) := by
  have z := Nat.mul_le_mul_left q (adjacent hk N u)
  rw [Nat.mul_add] at z
  exact Nat.le_trans (Nat.add_le_add_left
    ((r_mono k cover).trans (Erdos142JumpDoubling.blocks (k:=k) (by omega) u q)) _) z

open Filter Erdos142General.Periodic
open scoped Topology Asymptotics

/-- If the two progression lengths have asymptotically equal maxima,
the independently specified periodic equivalent follows at the longer length. -/
theorem equivalent_of_length_ratio {k p : ℕ} (hk : 3≤k) (hp : p.Prime) (pk : p≤k)
    (h : Tendsto (fun n : ℕ => (r (k/p) n:ℝ)/r k n) atTop (𝓝 1)) :
    (fun n : ℕ => (r k n:ℝ)) ~[atTop] (fun n : ℕ => (n:ℝ)*rho k n) := by
  have above : 1<(p:ℝ) := by exact_mod_cast hp.one_lt
  apply (Erdos142SingleDilation.of_one_limit (a:=(p:ℝ)) (b:=(p:ℝ)) hk above ?_).2
  have lower : Tendsto (fun n : ℕ => ((p:ℝ)-1)+(r (k/p) n:ℝ)/r k n) atTop (𝓝 (p:ℝ)) := by
    simpa only [sub_add_cancel] using tendsto_const_nhds (x:=(p:ℝ)-1) |>.add h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have rp : (0:ℝ)<r k n := by exact_mod_cast r_pos (by omega) hn
    rw [←Nat.cast_mul,Nat.floor_natCast]
    have bound : ((p-1:ℕ):ℝ)*(r k n:ℝ)+r (k/p) n≤r k (p*n) := by exact_mod_cast prime hp pk n
    rw [Nat.cast_sub hp.pos,Nat.cast_one] at bound
    apply (le_div_iff₀ rp).mpr
    rwa [add_mul,div_mul_cancel₀ _ rp.ne']
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have rp : (0:ℝ)<r k n := by exact_mod_cast r_pos (by omega) hn
    rw [←Nat.cast_mul,Nat.floor_natCast]
    apply (div_le_iff₀ rp).mpr
    exact_mod_cast Erdos142JumpDoubling.blocks (k:=k) (by omega) n p

end Erdos142MixedLengths
