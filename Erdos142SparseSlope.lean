import Erdos142StrideSpectrum

/-! # Propagating a supersaturation slope to shorter residue classes

For a sparse expanding witness, progressions lost when passing to residue
classes provide a quantitative surplus above the calibrated threshold. -/
namespace Erdos142SparseSlope
open Finset Erdos142General Erdos142DirectionSupport Erdos142StrideSpectrum
open scoped Classical

/-- Any common lower supersaturation slope on the short intervals applies
to the full source after discarding steps not divisible by the modulus. -/
theorem rows {k N q H a b : ℕ} (hk : 2≤k) (hq : 0<q) (room : N≤q*H)
    (B : Finset ℕ) (fit : B⊆range N)
    (cal : ∀S⊆range H, a*S.card≤a*r k H+b*(progressions k H S).card) :
    a*B.card≤a*q*r k H+b*((progressions k N B).filter (fun w => q∣w.2)).card := by
  classical
  let R (c : ℕ) := (range H).filter (fun x => q*x+c∈B)
  have total : B.card≤∑c∈range q,(R c).card := by
    rw [←card_sigma]
    apply card_le_card_of_injOn (fun x => (⟨x%q,x/q⟩ : Σ _ : ℕ, ℕ))
    · intro x hx
      refine mem_sigma.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩⟩
      · exact (Nat.div_lt_iff_lt_mul hq).mpr ((mem_range.mp (fit hx)).trans_le (by simpa [mul_comm] using room))
      · simpa [Nat.div_add_mod] using hx
    · intro x _ y _ eq
      have r := congrArg Sigma.fst eq
      have u := congrArg (fun t : Σ _ : ℕ, ℕ => t.2) eq
      change x%q=y%q at r
      change x/q=y/q at u
      rw [←Nat.div_add_mod x q,u,r,Nat.div_add_mod]
  let E := (progressions k N B).filter (fun w => q∣w.2)
  let enc (t : Σ _ : ℕ, ℕ×ℕ) := (q*t.2.1+t.1,q*t.2.2)
  have edges : (∑c∈range q,(progressions k H (R c)).card)≤E.card := by
    rw [←card_sigma]
    apply card_le_card_of_injOn enc
    · rintro ⟨c,w⟩ mem
      obtain ⟨hc,hw⟩ := mem_sigma.mp mem
      obtain ⟨_,pos,all⟩ := mem_filter.mp hw
      have contains (j : ℕ) (hj : j<k) : q*w.1+c+j*(q*w.2)∈B := by
        have hrow := (mem_filter.mp (all j (mem_range.mpr hj))).2
        rw [show q*w.1+c+j*(q*w.2)=q*(w.1+j*w.2)+c by ring]
        exact hrow
      have l := mem_range.mp (fit (contains 0 (by omega)))
      have u := mem_range.mp (fit (contains 1 (by omega)))
      simp only [zero_mul,add_zero,one_mul] at l u
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr l,mem_range.mpr (by change q*w.2<N;omega)⟩,
        Nat.mul_pos hq pos,fun j hj => contains j (mem_range.mp hj)⟩,dvd_mul_right ..⟩
    · rintro ⟨c,w⟩ hx ⟨i,v⟩ hy e
      have c1 := mem_range.mp (mem_sigma.mp hx).1
      have c2 := mem_range.mp (mem_sigma.mp hy).1
      have e1 : q*w.1+c=q*v.1+i := congrArg Prod.fst e
      have e2 : q*w.2=q*v.2 := congrArg Prod.snd e
      have ci : c=i := by
        simpa [Nat.mod_eq_of_lt c1,Nat.mod_eq_of_lt c2] using congrArg (·%q) e1
      subst i
      have wv := Prod.ext (Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel e1))
        (Nat.eq_of_mul_eq_mul_left hq e2)
      rw [wv]
  calc
    _ ≤ a*(∑c∈range q,(R c).card) := Nat.mul_le_mul_left a total
    _ = ∑c∈range q,a*(R c).card := mul_sum ..
    _ ≤ ∑c∈range q,(a*r k H+b*(progressions k H (R c)).card) :=
      sum_le_sum fun c _ => cal _ (filter_subset ..)
    _ = a*q*r k H + b*∑c∈range q,(progressions k H (R c)).card := by
      rw [sum_add_distrib,Finset.sum_const,card_range,nsmul_eq_mul,Finset.mul_sum]; simp only [Nat.cast_id]; ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left b edges) _

/-- Near an optimal excess slope, the discarded cross-residue edges force
a fixed gain in total capacity at the earlier scale. -/
theorem discharge {k N q Q H a b m K : ℕ} [NeZero q] (hk : 3≤k) (hm : 0 < m)
    (room : 2*N≤q*Q) (fitH : N≤q*H) (B : Finset ℕ) (fit : B⊆range N)
    (budget : (progressions k N B).card ≤ m*B.card)
    (gap : 1024*m*r k (64*Q)<7*B.card*r k (2*m))
    (expand : ∀U⊆B, 2*U.card≤B.card → U.card≤K*(boundary k N B U).card)
    (cal : ∀S⊆range H, a*S.card≤a*r k H+b*(progressions k H S).card) :
    K*k*(a*B.card)+b*B.card≤K*k*(a*q*r k H+b*(progressions k N B).card) := by
  classical
  let E := progressions k N B
  have hp := NeZero.pos q
  have cuts := stride_bound (p:=q) (h:=1) hk hm hp room (1:ZMod q) (by intro x y e;simpa using e)
    B fit budget (by simpa using gap) expand
  have pt (w : ℕ×ℕ) :
      min (k*1) (2*(k-1)*Erdos142StrideSpectrum.dist ((1:ZMod q)*(w.2:ZMod q))) ≤
      if ¬q∣w.2 then k else 0 := by
    by_cases dvd : q∣w.2
    · have eq : (w.2:ZMod q)=0 := (ZMod.natCast_eq_zero_iff ..).mpr dvd
      simp [dvd,eq,Erdos142StrideSpectrum.dist]
    · rw [ite_eq_left dvd];simpa only [mul_one] using min_le_left (k*1) (2*(k-1)*Erdos142StrideSpectrum.dist ((1:ZMod q)*(w.2:ZMod q)))
  have count := cuts.trans (Nat.mul_le_mul_left K (sum_le_sum (s:=E) (fun w _ => pt w)))
  rw [one_mul,←sum_filter,sum_const,nsmul_eq_mul] at count
  have partition := card_filter_add_card_filter_not (s:=E) (fun w=>q∣w.2)
  have localBound := rows (by omega : 2≤k) hp fitH B fit cal
  change a*B.card ≤ a*q*r k H+b*(E.filter (fun w=>q∣w.2)).card at localBound
  change _≤K*k*(a*q*r k H+b*E.card)
  have p₁ := Nat.mul_le_mul_left b count
  have p₂ := Nat.mul_le_mul_left (K*k) localBound
  have p₃ := congrArg (fun j => K*k*b*j) partition
  nlinarith only [p₁,p₂,p₃]

/-- If the source nearly realizes the same excess slope, the saving is a
lower bound for the true earlier extremal number at this modulus. -/
theorem earlier_gain {k N q Q H a b m K e : ℕ} [NeZero q] (hk : 3≤k) (hm : 0 < m)
    (room : 2*N≤q*Q) (fitH : N≤q*H) (B : Finset ℕ) (fit : B⊆range N)
    (budget : (progressions k N B).card ≤ m*B.card)
    (gap : 1024*m*r k (64*Q)<7*B.card*r k (2*m))
    (expand : ∀U⊆B, 2*U.card≤B.card → U.card≤K*(boundary k N B U).card)
    (cal : ∀S⊆range H, a*S.card≤a*r k H+b*(progressions k H S).card)
    (close : a*r k N+b*(progressions k N B).card≤a*B.card+e) :
    K*k*(a*r k N)+b*B.card≤K*k*(a*q*r k H+e) := by
  have gain := discharge hk hm room fitH B fit budget gap expand cal
  have tight := Nat.mul_le_mul_left (K*k) close
  nlinarith only [gain,tight]

end Erdos142SparseSlope
