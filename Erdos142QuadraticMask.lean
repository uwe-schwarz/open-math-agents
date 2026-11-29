import Mathlib

/-! A pure quadratic rectification on a circle mask of length 751/3000.
The finite interpolation certificate uses exact real linear arithmetic. -/

namespace Erdos142QuadraticMask

/-- Coordinates scaled by 18000. -/
def Bands (u : ℝ) : Prop := (0 ≤ u ∧ u ≤ 1853) ∨ (3347 ≤ u ∧ u < 6000)

noncomputable def folded (u : ℝ) : ℝ := if u ≤ 1853 then u else u-4500

private def eval (a b c v : ℝ) (j : ℕ) : ℝ :=
  a+b*j+c*(j:ℝ)^2+v*(-1:ℝ)^j

/- A certificate splits on a sample's lower/upper band. At a rejected leaf,
linear arithmetic derives a contradiction. At a surviving leaf every band is
known, and substitution checks the fold. The search order affects only runtime. -/
declare_syntax_cat bandCert
syntax "noBand" : bandCert
syntax "fullBand" : bandCert
syntax "(" ident bandCert bandCert ")" : bandCert
syntax "check_bands " ident bandCert : tactic

macro_rules
  | `(tactic| check_bands $_ noBand) => `(tactic| (exfalso; linarith))
  | `(tactic| check_bands $j:ident fullBand) =>
    `(tactic| (interval_cases $j <;> norm_num [folded, eval] <;> (try split_ifs) <;> linarith))
  | `(tactic| check_bands $j:ident ($h:ident $p:bandCert $q:bandCert)) =>
    `(tactic| (rcases ($h) with ⟨lower, upper⟩ | ⟨lower, upper⟩
               · check_bands $j $p
               · check_bands $j $q))

set_option maxHeartbeats 8000000 in
/-- On eleven samples the folded alternating part is constant. -/
private theorem band_table (a b c v : ℝ) (hv : v=0 ∨ v=2250 ∨ v = -2250)
    (h : ∀ j<11, Bands (eval a b c v j)) (j : ℕ) (hj : j<11) :
    folded (eval a b c v j) - (a+b*j+c*(j:ℝ)^2) = folded (eval a b c v 0) - a := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have h9 := h 9 (by decide)
  have h10 := h 10 (by decide)
  clear h
  rcases hv with rfl | rfl | rfl <;>
    norm_num [eval,Bands] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · check_bands j (h2 (h7 (h8 (h3 (h4 (h5 (h1 (h0 (h6 (h9 (h10 fullBand noBand) noBand) noBand)
      noBand) noBand) noBand) noBand) noBand) (h10 noBand noBand)) (h0 (h3 (h10 noBand (h5 noBand
      noBand)) noBand) (h9 noBand noBand))) (h0 (h1 (h6 noBand (h10 noBand noBand)) (h9 (h10 noBand
      noBand) (h5 noBand noBand))) (h3 (h5 noBand noBand) (h1 noBand (h5 (h9 noBand noBand) (h4
      noBand (h7 (h10 noBand noBand) (h6 noBand (h8 (h10 noBand noBand) (h9 noBand (h10 noBand
      fullBand)))))))))))
  · check_bands j (h0 (h1 (h2 (h3 noBand noBand) (h5 noBand noBand)) (h2 (h3 noBand noBand) (h3
      noBand noBand))) (h1 (h6 (h7 noBand noBand) (h2 noBand (h3 (h4 noBand (h5 (h7 (h8 noBand (h9
      (h10 noBand fullBand) noBand)) noBand) noBand)) noBand))) (h2 (h3 noBand noBand) (h3 noBand
      noBand))))
  · check_bands j (h0 (h1 (h2 (h3 noBand noBand) (h3 noBand noBand)) (h4 (h2 (h3 noBand (h5 noBand
      (h6 (h7 noBand (h8 (h9 noBand (h10 fullBand noBand)) noBand)) noBand))) noBand) (h5 noBand
      noBand))) (h1 (h2 (h3 noBand noBand) (h3 noBand noBand)) (h4 (h7 noBand noBand) (h5 noBand
      noBand))))

private def third (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  x (j+3) - 3*x (j+2) + 3*x (j+1) - x j

private theorem third_eval (a b c v : ℝ) (j : ℕ) :
    third (eval a b c v) j = -8*v*(-1:ℝ)^j := by
  simp only [third,eval,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_add]
  ring

private theorem bounds {x : ℝ} (h : Bands x) : 0≤x ∧ x<6000 := by
  rcases h with ⟨l,r⟩|⟨l,r⟩ <;> constructor <;> linarith

/-- The alternating integer carries, and a polynomial representation, on a finite window. -/
private theorem lift {k : ℕ} (hk : 4≤k) (x : ℕ → ℝ)
    (hB : ∀ j<k, Bands (x j))
    (hmod : ∀ j, j+3<k → ∃ t : ℤ, third x j=18000*t) :
    ∃ a b c v : ℝ, (v=0 ∨ v=2250 ∨ v = -2250) ∧ ∀ j<k, x j=eval a b c v j := by
  obtain ⟨t0,ht⟩ := hmod 0 (by omega)
  have hh (j) (hj : j<k) := bounds (hB j hj)
  have htBound : -1≤t0 ∧ t0≤1 := by
    obtain ⟨h0,H0⟩ := hh 0 (by omega)
    obtain ⟨h1,H1⟩ := hh 1 (by omega)
    obtain ⟨h2,H2⟩ := hh 2 (by omega)
    obtain ⟨h3,H3⟩ := hh 3 (by omega)
    norm_num [third] at ht
    have l : (-2:ℝ)<t0 := by linarith
    have r : (t0:ℝ)<2 := by linarith
    have : (-2:ℤ)<t0 := by exact_mod_cast l
    have : t0<(2:ℤ) := by exact_mod_cast r
    omega
  have recurrence (j : ℕ) (hj : j+4<k) : third x (j+1) = -third x j := by
    obtain ⟨u,hu⟩ := hmod j (by omega)
    obtain ⟨v,hv⟩ := hmod (j+1) (by omega)
    obtain ⟨h0,H0⟩ := hh j (by omega)
    obtain ⟨h1,H1⟩ := hh (j+1) (by omega)
    obtain ⟨h3,H3⟩ := hh (j+3) (by omega)
    obtain ⟨h4,H4⟩ := hh (j+4) hj
    have e : third x (j+1)+third x j = x (j+4)-2*x (j+3)+2*x (j+1)-x j := by
      simp only [third,Nat.add_assoc]; ring
    have r : (↑(v+u):ℝ)<1 := by push_cast; linarith
    have l : (-1:ℝ)<↑(v+u) := by push_cast; linarith
    have r' : v+u<(1:ℤ) := by exact_mod_cast r
    have l' : (-1:ℤ)<v+u := by exact_mod_cast l
    have h0 : v+u=0 := by omega
    have h0' : (v:ℝ)+u=0 := by exact_mod_cast h0
    linarith
  let v : ℝ := -2250*t0
  let a := x 0-v
  let c := (x 2-2*x 1+x 0-4*v)/2
  let b := x 1-a-c+v
  refine ⟨a,b,c,v,?_,?_⟩
  · obtain ⟨lo,hi⟩ := htBound
    dsimp [v]
    interval_cases t0 <;> norm_num
  have same (j) (hj : j+3<k) : third x j=third (eval a b c v) j := by
    rw [third_eval]
    induction j with
    | zero => simp [v,ht]; ring
    | succ j ih =>
      rw [recurrence j (by omega),ih (by omega),pow_succ]
      ring
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hsmall : j<3
    · interval_cases j <;> norm_num [eval,a,b,c] <;> ring
    · let t := j-3
      have he : j=t+3 := by dsimp [t]; omega
      have h3 := same t (by omega)
      simp only [third] at h3
      rw [←he,ih (t+2) (by omega) (by omega),ih (t+1) (by omega) (by omega),
        ih t (by omega) (by omega)] at h3
      linarith

/-- On an eleven-term modular quadratic in the mask, the specified fold is one
ordinary quadratic. The scaled integer formulation applies to grids of every modulus. -/
theorem eleven (x : ℕ → ℝ) (hB : ∀ j<11, Bands (x j))
    (hmod : ∀ j, j+3<11 → ∃ t : ℤ,
      x (j+3)-3*x (j+2)+3*x (j+1)-x j=18000*t) :
    ∃ a b c : ℝ, ∀ j<11, folded (x j)=a+b*j+c*(j:ℝ)^2 := by
  obtain ⟨a,b,c,v,hv,he⟩ := lift (k:=11) (by decide) x hB hmod
  have hb (j) (hj : j<11) : Bands (eval a b c v j) := he j hj ▸ hB j hj
  refine ⟨folded (eval a b c v 0),b,c,?_⟩
  intro j hj
  rw [he j hj]
  linarith [band_table a b c v hv hb j hj]

/-- Every third difference of the folded values vanishes throughout a longer window. -/
theorem rectified_differences {k : ℕ} (hk : 11 ≤ k) (x : ℕ → ℝ)
    (hB : ∀ j<k, Bands (x j))
    (hmod : ∀ j, j+3<k → ∃ t : ℤ,
      x (j+3)-3*x (j+2)+3*x (j+1)-x j=18000*t)
    (j : ℕ) (hj : j+3<k) :
    folded (x (j+3))-3*folded (x (j+2))+3*folded (x (j+1))-folded (x j) = 0 := by
  let s := min j (k-11)
  let v := j-s
  have hsj : s+v=j := by dsimp [s,v]; omega
  have hloc : v+3<11 := by dsimp [v,s]; omega
  have hwin (u) (hu : u<11) : s+u<k := by dsimp [s]; omega
  have hm (u) (hu : u+3<11) : ∃ t : ℤ, x (s+(u+3))-3*x (s+(u+2))+
      3*x (s+(u+1))-x (s+u)=18000*t := by
    simpa only [Nat.add_assoc] using hmod (s+u) (by simpa only [Nat.add_assoc] using hwin _ hu)
  obtain ⟨a,b,c,he⟩ := eleven (fun i => x (s+i)) (fun u hu => hB _ (hwin u hu)) hm
  have h i (hi : i<4) : folded (x (j+i))=
      a+b*((v+i:ℕ):ℝ)+c*((v+i:ℕ):ℝ)^2 := by
    simpa only [←Nat.add_assoc,hsj] using he (v+i) (by omega)
  have h0 := h 0 (by decide)
  simp only [Nat.add_zero] at h0
  rw [h0,h 1 (by decide),h 2 (by decide),h 3 (by decide)]
  push_cast
  ring

/-- All folded samples on a window of any length at least eleven agree with
one real quadratic. -/
theorem rectified_polynomial {k : ℕ} (hk : 11 ≤ k) (x : ℕ → ℝ)
    (hB : ∀ j<k, Bands (x j))
    (hmod : ∀ j, j+3<k → ∃ t : ℤ,
      x (j+3)-3*x (j+2)+3*x (j+1)-x j=18000*t) :
    ∃ a b c : ℝ, ∀ j<k, folded (x j)=a+b*j+c*(j:ℝ)^2 := by
  obtain ⟨a,b,c,hinit⟩ := eleven x (fun j hj => hB j (by omega))
    (fun j hj => hmod j (by omega))
  refine ⟨a,b,c,?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hsmall : j<3
    · exact hinit j (by omega)
    · let t := j-3
      have ht : j=t+3 := by dsimp [t]; omega
      have hrec := rectified_differences hk x hB hmod t (by omega)
      rw [←ht,ih (t+2) (by omega) (by omega),ih (t+1) (by omega) (by omega),
        ih t (by omega) (by omega)] at hrec
      rw [ht] at *
      push_cast at *
      linear_combination hrec

end Erdos142QuadraticMask
