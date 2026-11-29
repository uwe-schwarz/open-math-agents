import Erdos142LeafPeeling

/-! Successive overlapping copies force concentration into four short
intervals at the 11/7 dilation. Two further placements charge both ends
of the first interval. -/
namespace Erdos142InnerLeaves
open Finset Filter Erdos142Partial Erdos142LeafPacking Erdos142DensityCells

private abbrev P : ℕ := 16777216
private def w (j : ℕ) := 6*P + if j≤24 then 3*2^(24-j) else 0
private def pos (j : ℕ) : Fin 4→ℕ := ![0,18*P-w j,24*P,42*P-w j]
private def delta (j : ℕ) := w j-w (j+1)
private def cut (j : ℕ) : Fin 4→ℕ := ![w (j+1),18*P-w j,24*P+w (j+1),42*P-w j]

private def fill (src dst : Fin 5→ℕ) (width : Fin 5→ℕ) (span : ℕ) : Layout where
  src i := if h : i.val<5 then src ⟨i.val,h⟩ else src 0
  dst i := if h : i.val<5 then dst ⟨i.val,h⟩ else dst 0
  width i := if h : i.val<5 then width ⟨i.val,h⟩ else 0
  span := span

private def tail (s : Bool) : Layout :=
  fill ![24,12,12,24,if s then 5 else 0]
    (if s then ![0,16,46,60,37] else ![0,14,44,60,28]) ![6,6,6,6,1] 66

private def legal (L : Layout) := (∀i,L.dst i+L.width i≤L.span) ∧
  (∀i j,i≠j → L.dst i+L.width i≤L.dst j ∨ L.dst j+L.width j≤L.dst i) ∧
  (∀i j k, L.AllCompatible i j k)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 65000 in
private theorem tail_ok (s : Bool) : legal (tail s) := by
  cases s <;> unfold legal Layout.AllCompatible Layout.CompatibleFor <;> decide

private def full (A : Finset ℕ) (n j : ℕ) (i : Fin 4) := mass A (pos j i*n) (w j*n)
private def strip (A : Finset ℕ) (n j : ℕ) (i : Fin 4) := mass A (cut j i*n) (delta j*n)
private def pool (A : Finset ℕ) (n j : ℕ) := ∑i : Fin 4, full A n j i

private theorem count {L : Layout} (g : legal L) (A : Finset ℕ) (af : ThreeAPFree (A : Set ℕ))
    (m : ℕ) :
    ∑i : Fin 5, mass A (L.src ⟨i.val,by omega⟩*m) (L.width ⟨i.val,by omega⟩*m)
      ≤rothNumberNat (L.span*m) := by
  have all := L.packing_all g.1 g.2.1 g.2.2 m A af
  simp_rw [Layout.part_mass_all] at all
  let f (i : Fin 9) := mass A (L.src i*m) (L.width i*m)
  change ∑i : Fin 9,f i≤_ at all
  change ∑i : Fin 5,f ⟨i.val,by omega⟩≤_
  simp [Fin.sum_univ_succ] at all ⊢
  change f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+(f 7+f 8)))))))≤_ at all
  change f 0+(f 1+(f 2+(f 3+f 4)))≤_
  omega

private theorem sumwidth : ∀j : Fin 25,w (j.val+1)+delta j.val=w j.val := by decide
private theorem adjoining : ∀(j : Fin 25) (s : Fin 4),
    (pos j.val s=pos (j.val+1) s ∧ pos j.val s+w (j.val+1)=cut j.val s) ∨
    (pos j.val s=cut j.val s ∧ cut j.val s+delta j.val=pos (j.val+1) s) := by decide

private theorem split (A : Finset ℕ) (n : ℕ) (j : Fin 25) (s : Fin 4) :
    full A n j.val s=full A n (j.val+1) s+strip A n j.val s := by
  dsimp only [full,strip]
  rcases adjoining j s with ⟨h1,h2⟩|⟨h1,h2⟩
  · have h := mass_add A (pos j.val s*n) (w (j.val+1)*n) (delta j.val*n)
    rw [←Nat.add_mul,sumwidth,←Nat.add_mul,h2] at h
    rw [h,h1]
  · have h := mass_add A (cut j.val s*n) (delta j.val*n) (w (j.val+1)*n)
    rw [←Nat.add_mul,Nat.add_comm (delta j.val),sumwidth,←Nat.add_mul,h2] at h
    rw [h1,h,Nat.add_comm]

private theorem pool_split (A : Finset ℕ) (n : ℕ) (j : Fin 25) :
    pool A n j.val=pool A n (j.val+1)+∑i : Fin 4, strip A n j.val i := by
  unfold pool
  rw [←sum_add_distrib]
  exact sum_congr rfl (fun i _=>split A n j i)

private def parent (s : Fin 4) : ℕ := if s.val<2 then 0 else 24*P
private def other (s : Fin 4) : ℕ := if s.val<2 then 24*P else 0
/-- Five disjoint output intervals translate two full source blocks and a second
copy of their designated overlap. -/
private def solid (j : ℕ) (s : Fin 4) : Layout :=
  let b:=parent s
  let o:=other s
  let l:=cut j s
  let u:=l+delta j
  let t:=if s.val<2 then 0 else 12*P
  let v:=if s.val<2 then 24*P else 0
  fill ![b,l,l,u,o] ![b+t,l+t,l+t+12*P,u+t+12*P,o+v]
    ![l-b,delta j,delta j,b+18*P-u,18*P] (66*P)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem solid_ok : ∀j : Fin 24,∀s,legal (solid j.val s) := by
  unfold legal Layout.AllCompatible Layout.CompatibleFor
  decide

private theorem within : ∀(j : Fin 24) (s : Fin 4),parent s≤cut j.val s ∧
    cut j.val s+delta j.val≤parent s+18*P := by decide

private theorem solid_test (A : Finset ℕ) (af : ThreeAPFree (A : Set ℕ)) (n : ℕ)
    (j : Fin 24) (s : Fin 4) :
    pool A n 0+strip A n j.val s≤rothNumberNat ((66*P)*n) := by
  let b := parent s
  let o := other s
  let l := cut j.val s
  let d := delta j.val
  let u := l+d
  have ok := count (solid_ok j s) A af n
  simp [solid,fill,Fin.sum_univ_succ] at ok
  change mass A (b*n) ((l-b)*n)+(mass A (l*n) (d*n)+(mass A (l*n) (d*n)+
    (mass A (u*n) ((b+18*P-u)*n)+mass A (o*n) ((18*P)*n))))≤_ at ok
  obtain ⟨inside,edge⟩ := within j s
  change b≤l at inside
  change u≤b+18*P at edge
  have h1 := mass_add A (b*n) ((l-b)*n) ((b+18*P-l)*n)
  have h2 := mass_add A (l*n) (d*n) ((b+18*P-u)*n)
  have eq1 : l-b+(b+18*P-l)=18*P := by dsimp only [u] at edge;omega
  have eq2 : b+(l-b)=l := by omega
  have eq3 : d+(b+18*P-u)=b+18*P-l := by dsimp only [u] at *; omega
  simp only [←Nat.add_mul,eq1,eq2] at h1
  simp only [←Nat.add_mul,eq3] at h2
  change mass A (l*n) ((b+18*P-l)*n)=mass A (l*n) (d*n)+
    mass A (u*n) ((b+18*P-u)*n) at h2
  have half (i : ℕ) : mass A (i*n) ((18*P)*n)=
      mass A (i*n) ((9*P)*n)+mass A ((i+9*P)*n) ((9*P)*n) := by
    simpa only [←Nat.add_mul,show 9*P+9*P=18*P by decide] using
      mass_add A (i*n) ((9*P)*n) ((9*P)*n)
  have t0 := half 0; have t1 := half (24*P)
  change pool A n 0+mass A (l*n) (d*n)≤_
  have fixed : pool A n 0 = mass A (b*n) ((18*P)*n)+mass A (o*n) ((18*P)*n) := by
    fin_cases s <;> simp [pool,full,w,pos,Fin.sum_univ_succ,b,o,parent,other,P] at t0 t1 ⊢ <;> omega
  rw [fixed]
  omega

private theorem solid_iterate (A : Finset ℕ) (af : ThreeAPFree (A : Set ℕ)) (n Y D : ℕ)
    (fit : rothNumberNat ((66*P)*n)≤Y) (start : Y≤pool A n 0+D) :
    ∀j≤24,Y≤pool A n j+(4*j+1)*D := by
  intro j hj
  induction j with
  | zero => simpa using start
  | succ j ih =>
    have prev := ih (by omega)
    let ix : Fin 24 := ⟨j,by omega⟩
    have limit (s : Fin 4) : strip A n j s≤D := by
      have now := (solid_test A af n ix s).trans fit
      change pool A n 0+strip A n j s≤Y at now
      omega
    have cost := sum_le_sum (s:=univ) (fun s _=>limit s)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at cost
    have sum := pool_split A n ⟨j,by omega⟩
    change pool A n j=pool A n (j+1)+∑i : Fin 4,strip A n j i at sum
    rw [show 4*(j+1)+1=(4*j+1)+4 by omega,Nat.add_mul]
    omega

private theorem mass_bound {A : Finset ℕ} (af : ThreeAPFree (A : Set ℕ)) (t d : ℕ) :
    mass A t d≤rothNumberNat d := by
  have f : ThreeAPFree ((A ∩ Ico t (t+d) : Finset ℕ) : Set ℕ) :=
    fun _ hx _ hy _ hz e=>af (mem_inter.mp hx).1 (mem_inter.mp hy).1 (mem_inter.mp hz).1 e
  simpa [mass,addRothNumber_Ico] using
    f.le_addRothNumber (inter_subset_right : A ∩ Ico t (t+d)⊆Ico t (t+d))

private def core (A : Finset ℕ) (m : ℕ) (i : Fin 4) := mass A ((12*i.val)*m) (6*m)

private theorem tail_test (A : Finset ℕ) (af : ThreeAPFree (A : Set ℕ)) (m : ℕ) (s : Bool) :
    2*core A m 1+2*core A m 2+mass A ((if s then 5 else 0)*m) m≤rothNumberNat (66*m) := by
  have h := count (tail_ok s) A af m
  cases s <;> simp [tail,fill,core,Fin.sum_univ_succ] at h ⊢ <;> omega

private theorem initial (A : Finset ℕ) (af : ThreeAPFree (A : Set ℕ)) (n : ℕ)
    (sub : A⊆range ((42*P)*n)) :
    2*A.card≤pool A n 0+2*rothNumberNat ((24*P)*n) := by
  have l := crop af 0 (18*P) (24*P) 0 n (Or.inl rfl)
  have r := crop af 0 (18*P) (24*P) (24*P) n (Or.inr rfl)
  have all : mass A 0 ((42*P)*n)=A.card := by simp [mass,Finset.inter_eq_left.mpr sub]
  have ll := mass_add A 0 ((9*P)*n) ((9*P)*n)
  have rr := mass_add A ((24*P)*n) ((9*P)*n) ((9*P)*n)
  norm_num [pool,full,w,pos,P,Fin.sum_univ_succ] at l r all ll rr ⊢
  rw [←Nat.add_mul] at ll
  simp only [←Nat.add_mul] at rr
  norm_num at ll rr
  omega

private abbrev K : ℕ := 2^160

theorem finite_growth (n : ℕ) :
    (10^8+1)*rothNumberNat ((42*P*(18*K))*n)≤
      10^8*rothNumberNat ((66*P*(18*K))*n) := by
  let h := 18*n
  let m := (18*K)*n
  let B := P*m
  let R (i : ℕ) := rothNumberNat (i*B)
  let X := R 42
  let Y := R 66
  let D := Y-X
  have top : X+D=Y := Nat.add_sub_of_le (rothNumberNat.monotone (Nat.mul_le_mul_right B (by decide : 42≤66)))
  have fine : 2^110*rothNumberNat h≤X := (Erdos142TiedLeaf.digits 110 h).trans
    (rothNumberNat.monotone (by dsimp [X,R,B,h,m,P,K]; omega))
  have coarse : 16384*rothNumberNat (3*m)≤X := (Erdos142TiedLeaf.digits 14 (3*m)).trans
    (rothNumberNat.monotone (by dsimp [X,R,B,P]; omega))
  have root := Erdos142TiedLeaf.approach (42*(P*K)) (24*(P*K)) 185 h (by decide) (by decide) (by decide)
  have rest := rothNumberNat_add_le ((24*(P*K)-1)*h) h
  have near : R 24≤R 22+185*D+rothNumberNat h := by
    have est := rest.trans (Nat.add_le_add_right root _)
    rw [show (24*(P*K)-1)*h+h=24*(P*K)*h by dsimp [P,K];omega] at est
    norm_num [R,X,Y,D,B,m,h,P,K,←Nat.mul_assoc] at est ⊢
    exact est
  have rb : 2*R 22≤Y := doubled 22 66 B (by decide)
  have mid : 2*R 8≤R 24 := doubled 8 24 B (by decide)
  have half : 10*R 4≤9*R 8 := by
    have step := roth_cluster_growth 2 (4*(P*(K*n))) (by decide)
    norm_num [R,B,m,P,K,←Nat.mul_assoc] at step ⊢
    exact step
  obtain ⟨A,sub,sz,af⟩ := rothNumberNat_spec ((42*P)*m)
  have size : A.card=X := by simpa [X,R,B,Nat.mul_assoc] using sz
  let E := 372*D+2*rothNumberNat h
  have init := initial A af m sub
  have init' : Y≤pool A m 0+E := by
    change 2*A.card≤pool A m 0+2*rothNumberNat ((24*P)*m) at init
    rw [Nat.mul_assoc] at init
    change 2*A.card≤pool A m 0+2*R 24 at init
    dsimp only [E]
    omega
  have cap : rothNumberNat ((66*P)*m)≤Y := by simp [Y,R,B,Nat.mul_assoc]
  have it := solid_iterate A af m Y E cap init' 24 (by decide)
  have sp := pool_split A m ⟨24,by decide⟩
  change pool A m 24=pool A m 25+_ at sp
  have small (s : Fin 4) : strip A m 24 s≤rothNumberNat (3*m) := by
    exact mass_bound af _ _
  have tailLoss := sum_le_sum (s:=univ) (fun s _=>small s)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at tailLoss
  have cleaned : Y≤(∑i : Fin 4,core A B i)+97*E+4*rothNumberNat (3*m) := by
    have ident : pool A m 25=∑i : Fin 4,core A B i := by
      apply sum_congr rfl
      intro i _
      fin_cases i <;> simp [full,core,w,pos,B,P,←Nat.mul_assoc]
    rw [ident] at sp
    change pool A m 24=(∑i : Fin 4,core A B i)+∑i : Fin 4,strip A m 24 i at sp
    omega
  have upper (i : Fin 4) : core A B i≤R 8 :=
    (mass_bound af _ _).trans (rothNumberNat.monotone (Nat.mul_le_mul_right B (by decide : 6≤8)))
  have c0 := upper 0; have c1 := upper 1; have c2 := upper 2; have c3 := upper 3
  have last0 := tail_test A af B false
  have last5 := tail_test A af B true
  change 2*core A B 1+2*core A B 2+mass A (0*B) B≤Y at last0
  change 2*core A B 1+2*core A B 2+mass A (5*B) B≤Y at last5
  have first : core A B 0 ≤ mass A (0*B) B+R 4+mass A (5*B) B := by
    have a := mass_add A (0*B) B (5*B)
    have b := mass_add A B (4*B) B
    have ub := mass_bound af B (4*B)
    change mass A (0*B) (6*B)≤mass A (0*B) B+rothNumberNat (4*B)+mass A (5*B) B
    rw [show B+5*B=6*B by omega,Nat.zero_mul,Nat.zero_add] at a
    rw [show 4*B+B=5*B by omega,show B+4*B=5*B by omega] at b
    simp only [Nat.zero_mul] at *
    omega
  simp [Fin.sum_univ_succ] at cleaned
  have ans : (10^8+1)*X≤10^8*Y := by
    change Y≤(core A B 0 + (core A B 1 + (core A B 2 + core A B 3)))+97*E+4*rothNumberNat (3*m) at cleaned
    dsimp only [E] at cleaned
    omega
  simpa only [X,Y,R,B,m,Nat.mul_assoc] using ans

private abbrev T : ℕ := 3^28
private abbrev baseSize : ℕ := P*(18*K)

/-- Removing one final ternary-scale block gives a strictly smaller dilation. -/
theorem smaller_finite (n : ℕ) :
    (2*10^8+1)*rothNumberNat ((42*T*baseSize)*n)≤
      (2*10^8)*rothNumberNat (((66*T-1)*baseSize)*n) := by
  let m := baseSize*n
  let X := rothNumberNat ((42*T)*m)
  let Y := rothNumberNat ((66*T-1)*m)
  let Z := rothNumberNat ((66*T)*m)
  have prev : (10^8+1)*X≤10^8*Z := by
    simpa only [X,Z,m,baseSize,Nat.mul_assoc,Nat.mul_left_comm P T,
      Nat.mul_left_comm (18*K) T] using finite_growth (T*n)
  have cost : 2^28*rothNumberNat m≤X := (Erdos142TiedLeaf.digits 28 m).trans
    (rothNumberNat.monotone (by dsimp [T];omega))
  have sub := rothNumberNat_add_le ((66*T-1)*m) m
  rw [show (66*T-1)*m+m=66*T*m by dsimp [T];omega] at sub
  change Z≤Y+rothNumberNat m at sub
  have ans : (2*10^8+1)*X≤(2*10^8)*Y := by omega
  simpa only [X,Y,m,Nat.mul_assoc] using ans

/-- Uniform growth on all sufficiently large lengths at an explicit
dilation below 11/7. -/
theorem growth :
    ∀ᶠ N : ℕ in atTop, ((3*10^8+1)/(3*10^8) : ℝ)*rothNumberNat N≤
      rothNumberNat ((66*3^28-1)*N/(42*3^28)) := by
  have h := roth_growth_eventually (a:=(66*T-1)*baseSize) (b:=42*T*baseSize)
    (p:=2*10^8+1) (q:=2*10^8) (by decide) (by decide) smaller_finite
    (c:=(3*10^8+1)/(3*10^8)) (by norm_num)
  filter_upwards [h] with N hn
  rwa [show ((66*T-1)*baseSize)*N/(42*T*baseSize)=(66*3^28-1)*N/(42*3^28) by
    dsimp [T,baseSize,P,K]; omega] at hn

end Erdos142InnerLeaves
