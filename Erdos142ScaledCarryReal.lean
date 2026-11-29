import Erdos142ScaledCarryPalette

/-! Soundness of the scaled-height rectangle test for ordinary real progressions. -/
namespace Erdos142ScaledCarryPalette

private theorem point_slice (i e H a b : ℤ) (hH : 0<H) (ab : b≤a+1)
    (T phase : ℝ) (cell : 4*(i:ℝ)≤T ∧ T<4*i+4)
    (pha : (a:ℝ)≤4*phase ∧ 4*phase≤b) :
    ∃ p ∈ slices i e H a b, (p.left:ℝ)≤T ∧ T<p.right ∧
      p.level=⌊(T-16*e)/(16*H)+phase⌋ := by
  let D : ℝ := 16*(H:ℝ)
  have pos : 0<D := by dsimp [D]; positivity
  let S : ℝ := (T-16*e)/D+phase
  let l : ℤ := ⌊S⌋
  let m : ℤ := (4*i-16*e+4*H*a)/(16*H)
  have h1 := Int.ediv_mul_le (4*i-16*e+4*H*a) (by positivity : (16*H:ℤ)≠0)
  have h2 := Int.lt_ediv_add_one_mul_self (4*i-16*e+4*H*a) (by positivity : 0<(16*H:ℤ))
  change m*(16*H)≤_ at h1
  change _<(m+1)*(16*H) at h2
  have p1 : (m:ℝ)*D≤4*i-16*e+4*H*a := by dsimp [D]; exact_mod_cast h1
  have p2 : 4*(i:ℝ)-16*e+4*H*a<((m:ℝ)+1)*D := by dsimp [D]; exact_mod_cast h2
  have l1 := mul_le_mul_of_nonneg_right (Int.floor_le S) pos.le
  have l2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one S) pos
  change (l:ℝ)*D≤S*D at l1
  change S*D<((l:ℝ)+1)*D at l2
  have eq : S*D=T-16*e+phase*D := by dsimp [S]; field_simp
  rw [eq] at l1 l2
  have low' := mul_le_mul_of_nonneg_right pha.1 (by positivity : 0≤4*(H:ℝ))
  have hi' := mul_le_mul_of_nonneg_right pha.2 (by positivity : 0≤4*(H:ℝ))
  have one : 1≤(H:ℝ) := by exact_mod_cast (show (1:ℤ)≤H by omega)
  have spread := mul_le_mul_of_nonneg_right (show (b:ℝ)≤a+1 by exact_mod_cast ab)
    (by positivity : 0≤4*(H:ℝ))
  have ml : m≤l ∧ l≤m+1 := by
    constructor
    · by_contra! h
      have less : (l:ℝ)+1≤m := by exact_mod_cast (show l+1≤m by omega)
      have hle := mul_le_mul_of_nonneg_right less pos.le
      dsimp only [D] at *
      nlinarith only [l2,hle,p1,low',cell.1]
    · by_contra! h
      have less : (m:ℝ)+2≤l := by exact_mod_cast (show m+2≤l by omega)
      have hle := mul_le_mul_of_nonneg_right less pos.le
      dsimp only [D] at *
      nlinarith only [l1,hle,p2,hi',cell.2,spread,one]
  refine ⟨⟨l,max (4*i) (16*e+16*H*l-4*H*b),
    min (4*i+4) (16*e+16*H*(l+1)-4*H*a)⟩,?_,?_,?_,rfl⟩
  · apply List.mem_map.mpr
    exact ⟨l, (by change l ∈ [m, m + 1]; simp; omega),rfl⟩
  · dsimp only
    push_cast
    apply max_le cell.1
    dsimp only [D] at l1
    nlinarith only [l1,hi']
  · dsimp only
    push_cast
    apply lt_min cell.2
    dsimp only [D] at l2
    nlinarith only [l2,low']

private theorem bad_of_level {i j k u v w h a b : ℤ} (nz : h≠0) (ab : b≤a+1)
    {x y z phase : ℝ} (row : x+z=2*y)
    (cx : 4*(i:ℝ)≤x ∧ x<4*i+4) (cy : 4*(j:ℝ)≤y ∧ y<4*j+4)
    (cz : 4*(k:ℝ)≤z ∧ z<4*k+4) (ph : (a:ℝ)≤4*phase ∧ 4*phase≤b)
    (ng : (⌊(x-16*u)/(16*|h|)+phase⌋+⌊(z-16*w)/(16*|h|)+phase⌋-
      2*⌊(y-16*v)/(16*|h|)+phase⌋)*h > |h|) : bad i j k u v w h a b=true := by
  have hh := abs_pos.mpr nz
  obtain ⟨l,hl,l0,l1,leq⟩ := point_slice i u |h| a b hh ab x phase cx ph
  obtain ⟨m,hm,m0,m1,meq⟩ := point_slice j v |h| a b hh ab y phase cy ph
  obtain ⟨r,hr,r0,r1,req⟩ := point_slice k w |h| a b hh ab z phase cz ph
  apply List.any_eq_true.mpr; refine ⟨l,hl,?_⟩
  apply List.any_eq_true.mpr; refine ⟨m,hm,?_⟩
  apply List.any_eq_true.mpr; refine ⟨r,hr,?_⟩
  apply decide_eq_true
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast l0.trans_lt l1
  · exact_mod_cast m0.trans_lt m1
  · exact_mod_cast r0.trans_lt r1
  · exact_mod_cast (show (l.left:ℝ)+r.left<2*m.right by linarith)
  · exact_mod_cast (show 2*(m.left:ℝ)<l.right+r.right by linarith)
  · rw [leq,meq,req]
    simpa [Int.cast_abs] using ng

/-- Every real candidate progression has a compatible signed reciprocal chart.
The endpoint and midpoint have been reduced into the common period [0,12);
the third coordinate may be any real number. -/
theorem real_compatible {p : List (List ℤ)} {a b : ℤ} (cert : checked p a b=true)
    (ab : b≤a+1) {x y z phase : ℝ} (row : x+z=2*y)
    (xfit : 0≤x ∧ x<12) (yfit : 0≤y ∧ y<12)
    {u v w : ℤ} (ut : u∈([0,1,2]:List ℤ)) (vt : v∈([0,1,2]:List ℤ))
    (wt : w∈([0,1,2]:List ℤ)) (ux : u∈colors p (⌊4*x⌋-4*u))
    (vy : v∈colors p (⌊4*y⌋-4*v)) (wz : w∈colors p (⌊4*z⌋-4*w))
    (ph : (a:ℝ)≤4*phase ∧ 4*phase≤b) (hn : 2*v-u-w ≠0) :
    let h := 2*v-u-w
    ∃ θ ∈ ([phase,-phase] : List ℝ),
      (⌊(x-u)/|h|+θ⌋+⌊(z-w)/|h|+θ⌋-2*⌊(y-v)/|h|+θ⌋)*h≤|h| := by
  let i : ℤ := ⌊4*x⌋
  let j : ℤ := ⌊4*y⌋
  let k : ℤ := ⌊4*z⌋
  let h := 2*v-u-w
  have di := Int.floor_le (4*x)
  have dj := Int.floor_le (4*y)
  have dk := Int.floor_le (4*z)
  have ei := Int.lt_floor_add_one (4*x)
  have ej := Int.lt_floor_add_one (4*y)
  have ek := Int.lt_floor_add_one (4*z)
  change (i:ℝ)≤_ at di; change (j:ℝ)≤_ at dj; change (k:ℝ)≤_ at dk
  change _<(i:ℝ)+1 at ei; change _<(j:ℝ)+1 at ej; change _<(k:ℝ)+1 at ek
  have ib : 0≤ i ∧ i<48 := by
    constructor
    · by_contra! hh; have hh' : (i:ℝ)+1≤0 := by exact_mod_cast (show i+1≤0 by omega)
      linarith [xfit.1]
    · exact_mod_cast (show (i:ℝ)<48 by linarith [xfit.2])
  have jb : 0≤j ∧ j<48 := by
    constructor
    · by_contra! hh; have hh' : (j:ℝ)+1≤0 := by exact_mod_cast (show j+1≤0 by omega)
      linarith [yfit.1]
    · exact_mod_cast (show (j:ℝ)<48 by linarith [yfit.2])
  have off : k-(2*j-i)∈([-1,0,1]:List ℤ) := by
    have lo : -2<k-(2*j-i) := by exact_mod_cast (show (-2:ℝ)<k-(2*j-i) by linarith)
    have hi : k-(2*j-i)<2 := by exact_mod_cast (show (k:ℝ)-(2*j-i)<2 by linarith)
    simp; omega
  have hi := List.all_eq_true.mp cert i.toNat (List.mem_range.mpr (by omega))
  have hj := List.all_eq_true.mp hi j.toNat (List.mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg ib.1,Int.toNat_of_nonneg jb.1] at hj
  have hg := List.all_eq_true.mp hj _ off
  simp only [add_sub_cancel] at hg
  have p1 := List.all_eq_true.mp hg u (by
    apply List.mem_filter.mpr; exact ⟨ut,by simpa using ux⟩)
  have p2 := List.all_eq_true.mp p1 v (by
    apply List.mem_filter.mpr; exact ⟨vt,by simpa using vy⟩)
  have p3 := List.all_eq_true.mp p2 w (by
    apply List.mem_filter.mpr; exact ⟨wt,by simpa using wz⟩)
  have qr (θ : ℝ) (f : (⌊(x-u)/|h|+θ⌋+⌊(z-w)/|h|+θ⌋-2*⌊(y-v)/|h|+θ⌋)*h>|h|) :
      (⌊(16*x-16*u)/(16*|h|)+θ⌋+⌊(16*z-16*w)/(16*|h|)+θ⌋-
        2*⌊(16*y-16*v)/(16*|h|)+θ⌋)*h>|h| := by
    convert f using 1; ring_nf
  change ∃ θ ∈ ([phase,-phase] : List ℝ),
    (⌊(x-u)/|h|+θ⌋+⌊(z-w)/|h|+θ⌋-2*⌊(y-v)/|h|+θ⌋)*h≤|h|
  by_contra! fail
  have bp := bad_of_level (i:=i) (j:=j) (k:=k) (x:=16*x) (y:=16*y) (z:=16*z) hn ab
    (by linarith) (by constructor <;> linarith) (by constructor <;> linarith)
    (by constructor <;> linarith) ph (qr phase (fail phase (by simp)))
  have bn := bad_of_level (i:=i) (j:=j) (k:=k) (x:=16*x) (y:=16*y) (z:=16*z) hn
    (show -a≤ -b+1 by omega) (by linarith) (by constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith)
    (by push_cast; constructor <;> linarith [ph.1,ph.2]) (qr (-phase) (fail (-phase) (by simp)))
  simp [hn,bp,bn] at p3

end Erdos142ScaledCarryPalette
