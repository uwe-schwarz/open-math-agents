import Erdos142PinnedDigits

/-! Uniform ordinary endpoint targets from two binary ternary words. -/
namespace Erdos142PinnedTransport
open Finset Erdos142CantorPruning
open scoped Classical

private def Words : ℕ → Type
  | 0 => Unit
  | n+1 => Words n × Fin 6

private instance wordType : (n : ℕ) → Fintype (Words n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd _ _ (wordType n) inferInstance

private def output : (n : ℕ) → Words n → ℕ
  | 0, _ => 0
  | n+1, w => output n w.1 + 3^n*(w.2.val/2)

private theorem out_lt (n : ℕ) (w : Words n) : output n w < 3^n := by
  induction n with
  | zero => simp [output]
  | succ n ih =>
    have bound := ih w.1
    have jp := w.2.isLt
    change output n w.1 + 3^n*(w.2.val/2) < 3^(n+1)
    rw [pow_succ]
    have d : w.2.val/2 ≤ 2 := by omega
    have mul := Nat.mul_le_mul_left (3^n) d
    omega

private structure Row where
  b : ℕ
  c : ℕ
  e : ℕ
  deriving DecidableEq

private def digit (s : ℕ) (alternate : Bool) : Row :=
  if s=0 then ⟨0,0,0⟩ else if s=1 then ⟨1,1,0⟩ else if s=2 then
    (if alternate then ⟨0,1,1⟩ else ⟨1,0,0⟩) else ⟨0,0,1⟩

private theorem digit_props {s : ℕ} (hs : s≤3) (a : Bool) :
    (digit s a).b ≤ 1 ∧ (digit s a).c ≤ 1 ∧ (digit s a).e ≤ 1 ∧
      2*(digit s a).b+3*(digit s a).e=s+(digit s a).c := by
  interval_cases s <;> cases a <;> decide

private def append (n : ℕ) (r : Row) (a : Fin 6) (coin : Bool) : Row :=
  let d := digit (a.val/2+r.e) coin
  ⟨r.b+3^n*d.b,r.c+3^n*d.c,d.e⟩

private def cyc : (n : ℕ) → Words n → Row
  | 0, _ => ⟨0,0,0⟩
  | n+1, w => append n (cyc n w.1) w.2 (w.2.val%2==1)

private def ord : (n : ℕ) → Words n → Row
  | 0, _ => ⟨0,0,0⟩
  | n+1, w => append n (if w.2.val<4 then cyc n w.1 else ord n w.1) w.2 false

private def Valid (n y : ℕ) (r : Row) : Prop :=
  r.b ∈ cube n ∧ r.c ∈ cube n ∧ r.e≤1 ∧ 2*r.b+3^n*r.e=y+r.c

private theorem append_valid {n y : ℕ} {r : Row} (v : Valid n y r) (a : Fin 6) (coin : Bool) :
    Valid (n+1) (y+3^n*(a.val/2)) (append n r a coin) := by
  obtain ⟨hb,hc,he,eq⟩ := v
  have lim := a.isLt
  obtain ⟨db,dc,de,digit_eq⟩ := digit_props (s:=a.val/2+r.e) (by omega) coin
  have extend {x i : ℕ} (hx : x∈cube n) (hi : i≤1) : x+3^n*i ∈ cube (n+1) := by
    interval_cases i
    · rw [Nat.mul_zero,Nat.add_zero]; exact mem_union_left _ hx
    · rw [Nat.mul_one,Nat.add_comm x]; exact mem_union_right _ (mem_image_of_mem (3^n+·) hx)
  refine ⟨extend hb db,extend hc dc,de,?_⟩
  dsimp only [append]
  rw [pow_succ]
  linear_combination eq + (3^n)*digit_eq

private theorem cyc_valid : ∀ n (w : Words n), Valid n (output n w) (cyc n w)
  | 0, _ => by simp [Valid,cyc,output,cube]
  | n+1, w => append_valid (cyc_valid n w.1) _ _

private theorem ord_valid : ∀ n (w : Words n), Valid n (output n w) (ord n w) ∧ (ord n w).e=0
  | 0, _ => by simp [Valid,ord,output,cube]
  | n+1, w => by
     have prev := ord_valid n w.1
     have cur := cyc_valid n w.1
     let r := if w.2.val<4 then cyc n w.1 else ord n w.1
     have vr : Valid n (output n w.1) r := by dsimp [r]; split_ifs <;> tauto
     refine ⟨append_valid vr _ _,?_⟩
     have bound := w.2.isLt
     have carry : w.2.val/2+r.e≤2 := by
       dsimp [r]; split_ifs
       · have he := cur.2.2.1; omega
       · rw [prev.2]; omega
     change (digit (w.2.val/2+r.e) false).e=0
     generalize w.2.val/2+r.e=k at carry ⊢
     interval_cases k <;> decide

private def pick (first : Bool) (r : Row) : ℕ := if first then r.b else r.c

private theorem lower_bound {n y : ℕ} {r : Row} (v : Valid n y r) (f : Bool) :
    pick f r < 3^n := by
  have lo := (digit_span n).2.2 _ v.1
  have hi := (digit_span n).2.2 _ v.2.1
  have eq := diameter_eq n
  cases f <;> dsimp [pick] <;> omega

private theorem pick_append (f : Bool) (n : ℕ) (r : Row) (a : Fin 6) (coin : Bool) :
    pick f (append n r a coin)=pick f r+3^n*pick f (digit (a.val/2+r.e) coin) := by
  cases f <;> rfl

private theorem sum_words {n : ℕ} (f : Words n × Fin 6 → ℕ) :
    (∑ w : Words (n+1), f w) = ∑ w : Words n, ∑ a : Fin 6, f (w,a) := by
  change (∑ w : Words n × Fin 6, f w) = _
  exact Fintype.sum_prod_type f

private def hit {α : Type*} [Fintype α] (f : α→ℕ) (x : ℕ) : ℕ :=
  ∑ v, if f v=x then 1 else 0

private theorem target_count : ∀ n (x : ℕ), x<3^n → hit (output n) x=2^n
  | 0, x, hx => by
    have ex : x=0 := by simpa using hx
    subst x
    decide
  | n+1, x, hx => by
    let R := 3^n
    have rp : 0<R := pow_pos (by decide) _
    have z : x%R<R := Nat.mod_lt x rp
    have eq := Nat.div_add_mod x R
    have top : x/R<3 := (Nat.div_lt_iff_lt_mul rp).mpr (by simpa [R,pow_succ,Nat.mul_comm] using hx)
    have factor (w : Words n) :
        (∑ a : Fin 6, if output n w + R*(a.val/2)=x then 1 else 0) =
          2*(if output n w=x%R then 1 else 0) := by
      have low := out_lt n w
      change output n w<R at low
      have iff (a : Fin 6) : output n w+R*(a.val/2)=x ↔
          output n w=x%R ∧ a.val/2=x/R := by
        constructor
        · intro h
          subst x
          simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low,Nat.add_mul_div_left,
            Nat.div_eq_of_lt low,rp]
        · rintro ⟨u,v⟩
          rw [u,v]; omega
      simp_rw [iff]
      by_cases same : output n w=x%R
      · simp only [same,true_and,ite_true]
        generalize x/R=j at top ⊢
        interval_cases j <;> decide
      · simp [same]
    change (∑ w : Words (n+1), if output (n+1) w=x then 1 else 0)=_
    rw [sum_words (n:=n) (f:=fun w=>if output (n+1) w=x then 1 else 0)]
    calc
      _ = ∑ w : Words n, 2*(if output n w=x%R then 1 else 0) :=
        sum_congr rfl (fun w _ => factor w)
      _ = 2 * hit (output n) (x%R) := by simp only [hit,mul_sum]
      _ = _ := by rw [target_count n _ z,pow_succ']

private theorem digit_count {e : ℕ} (he : e≤1) (f : Bool) (j : ℕ) :
    (∑ a : Fin 6, if pick f (digit (a.val/2+e) (a.val%2==1))=j then 1 else 0) ≤ 3 := by
  by_cases small : j≤1
  · interval_cases e <;> interval_cases j <;> cases f <;> decide
  · have fail (a : Fin 6) : pick f (digit (a.val/2+e) (a.val%2==1))≠j := by
      have al := a.isLt
      obtain ⟨db,dc,-,-⟩ := digit_props (s:=a.val/2+e) (by omega) (a.val%2==1)
      cases f <;> dsimp [pick] <;> omega
    simp [fail]

private theorem cyc_count : ∀ n (f : Bool) (x : ℕ),
    hit (fun w => pick f (cyc n w)) x ≤ 3^n
  | 0, f, x => by
    change (∑ _ : Unit, if (if f then (0:ℕ) else 0)=x then 1 else 0) ≤ 3^0
    cases f <;> by_cases h : x=0 <;> simp [h,eq_comm]
  | n+1, f, x => by
    let R := 3^n
    have rp : 0<R := pow_pos (by decide) _
    have factor (w : Words n) :
        (∑ a : Fin 6, if pick f (cyc (n+1) (w,a))=x then 1 else 0) ≤
          3*(if pick f (cyc n w)=x%R then 1 else 0) := by
      have val := cyc_valid n w
      have low := lower_bound val f
      change pick f (cyc n w)<R at low
      have iff (a : Fin 6) : pick f (cyc (n+1) (w,a))=x ↔
          pick f (cyc n w)=x%R ∧ pick f (digit (a.val/2+(cyc n w).e) (a.val%2==1))=x/R := by
        change pick f (append n (cyc n w) a _) = x ↔ _
        rw [pick_append]
        constructor
        · intro h
          subst x
          simp [R,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low,Nat.add_mul_div_left,
            Nat.div_eq_of_lt low,pow_pos (show 0<3 by decide)]
        · rintro ⟨a,b⟩
          have := Nat.div_add_mod x R
          change _+R*_=x
          rw [a,b]
          omega
      simp_rw [iff]
      by_cases same : pick f (cyc n w)=x%R
      · simpa [same] using digit_count val.2.2.1 f (x/R)
      · simp [same]
    change (∑ w : Words (n+1), if pick f (cyc (n+1) w)=x then 1 else 0) ≤ _
    rw [sum_words (n:=n) (f:=fun w=>if pick f (cyc (n+1) w)=x then 1 else 0)]
    calc
      _ ≤ ∑ w : Words n, 3*(if pick f (cyc n w)=x%R then 1 else 0) :=
        sum_le_sum (fun w _=>factor w)
      _ = 3*hit (fun w=>pick f (cyc n w)) (x%R) := by simp only [hit,mul_sum]
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ (cyc_count n f _)

private theorem ord_count : ∀ n (f : Bool) (x : ℕ),
    hit (fun w=>pick f (ord n w)) x ≤ 4*3^n
  | 0, f, x => by
    change (∑ _ : Unit, if (if f then (0:ℕ) else 0)=x then 1 else 0) ≤ 4*3^0
    cases f <;> by_cases h : x=0 <;> simp [h,eq_comm]
  | n+1, f, x => by
    let R := 3^n
    have necessary {r : Row} {y : ℕ} (val : Valid n y r) {a} (eq : pick f (append n r a false)=x) :
        pick f r=x%R := by
      rw [pick_append] at eq
      subst x
      simp [R,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (lower_bound val f)]
    have factor (w : Words n) :
        (∑ a : Fin 6, if pick f (ord (n+1) (w,a))=x then 1 else 0) ≤
          4*(if pick f (cyc n w)=x%R then 1 else 0) +
          2*(if pick f (ord n w)=x%R then 1 else 0) := by
      let g (a : Fin 6) : ℕ := if a.val<4 then
        (if pick f (cyc n w)=x%R then 1 else 0) else
        (if pick f (ord n w)=x%R then 1 else 0)
      calc
        _ ≤ ∑ a, g a := by
          apply sum_le_sum
          intro a _
          by_cases yes : pick f (ord (n+1) (w,a))=x
          · simp only [yes,ite_true]
            by_cases h : a.val<4
            · have eq := necessary (cyc_valid n w) (a:=a) (by simpa [ord,h] using yes)
              simp [g,h,eq]
            · have eq := necessary (ord_valid n w).1 (a:=a) (by simpa [ord,h] using yes)
              simp [g,h,eq]
          · simp [yes]
        _ = _ := by
          rw [Fin.sum_univ_six]
          dsimp [g]; ring
    change (∑ w : Words (n+1), if pick f (ord (n+1) w)=x then 1 else 0) ≤ _
    rw [sum_words (n:=n) (f:=fun w=>if pick f (ord (n+1) w)=x then 1 else 0)]
    calc
      _ ≤ ∑ w : Words n, (4*(if pick f (cyc n w)=x%R then 1 else 0) +
          2*(if pick f (ord n w)=x%R then 1 else 0)) := sum_le_sum fun w _=>factor w
      _ = 4*hit (fun w=>pick f (cyc n w)) (x%R) + 2*hit (fun w=>pick f (ord n w)) (x%R) := by
        simp only [hit,mul_sum,sum_add_distrib]
      _ ≤ _ := by have := cyc_count n f (x%R); have := ord_count n f (x%R); rw [pow_succ]; omega

private theorem word_card : ∀ n, Fintype.card (Words n)=6^n
  | 0 => by decide
  | n+1 => by
    change Fintype.card (Words n × Fin 6)=_
    rw [Fintype.card_prod,Fintype.card_fin,word_card n,pow_succ]

/-- Equal weights on the 6^n rows produce an exactly uniform ordinary
endpoint and two cube marginals of density at most four. -/
theorem law (n : ℕ) : ∃ Y B C : Fin (6^n) → ℕ,
    (∀ i, Y i < 3^n ∧ B i ∈ cube n ∧ C i ∈ cube n ∧ 2*B i=Y i+C i) ∧
    (∀ y < 3^n, (univ.filter (fun i => Y i=y)).card=2^n) ∧
    (∀ b, (univ.filter (fun i => B i=b)).card ≤ 4*3^n) ∧
    (∀ c, (univ.filter (fun i => C i=c)).card ≤ 4*3^n) := by
  classical
  let E := (Fintype.equivFinOfCardEq (word_card n)).symm
  refine ⟨fun i=>output n (E i),fun i=>(ord n (E i)).b,fun i=>(ord n (E i)).c,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨⟨hb,hc,_,eq⟩,ec⟩ := ord_valid n (E i)
    exact ⟨out_lt n _,hb,hc,by simpa [ec] using eq⟩
  · intro y hy
    calc
      _ = hit (output n) y := by
        simpa [hit] using (Equiv.sum_comp E (fun w => if output n w=y then (1:ℕ) else 0))
      _ = _ := target_count n y hy
  · intro b
    calc
      _ = hit (fun w=>pick true (ord n w)) b := by
        simpa [hit,pick] using (Equiv.sum_comp E (fun w=>if (ord n w).b=b then (1:ℕ) else 0))
      _ ≤ _ := ord_count n true b
  · intro c
    calc
      _ = hit (fun w=>pick false (ord n w)) c := by
        simpa [hit,pick] using (Equiv.sum_comp E (fun w=>if (ord n w).c=c then (1:ℕ) else 0))
      _ ≤ _ := ord_count n false c

private theorem preimage_count {ι : Type*} [Fintype ι] (f : ι→ℕ) (W : Finset ℕ) :
    (∑ i, if f i∈W then 1 else 0) =
      ∑ x∈W,(univ.filter (fun i => f i=x)).card := by
  classical
  calc
    _ = ∑ i, ∑ x∈W, if x=f i then (1:ℕ) else 0 := by simp
    _ = ∑ x∈W, ∑ i, if x=f i then (1:ℕ) else 0 := sum_comm
    _ = _ := by simp [eq_comm]

/-- The two deleted endpoint sets must carry all of the uniform target mass. -/
theorem cover (n : ℕ) (W D F : Finset ℕ) (bound : W ⊆ range (3^n))
    (stop : ∀ y ∈ W, ∀ b ∈ cube n, ∀ c ∈ cube n, 2*b=y+c → b∈D ∨ c∈F) :
    2^n * W.card ≤ 4*3^n*(D.card+F.card) := by
  classical
  obtain ⟨Y,B,C,valid,balanced,bmax,cmax⟩ := law n
  have cover' (i) : (if Y i∈W then 1 else 0) ≤
      (if B i∈D then 1 else 0)+(if C i∈F then 1 else 0) := by
    by_cases hy : Y i∈W
    · rcases stop _ hy _ (valid i).2.1 _ (valid i).2.2.1 (valid i).2.2.2 with hb|hc
      · simp [hy,hb]
      · simp [hy,hc]
    · simp [hy]
  have total := sum_le_sum (s:=univ) (fun i _ => cover' i)
  rw [sum_add_distrib,preimage_count,preimage_count,preimage_count] at total
  have eq : (∑ y ∈ W, (univ.filter (fun i=>Y i=y)).card) = 2^n*W.card := by
    rw [sum_congr rfl (fun y hy=> balanced y (mem_range.mp (bound hy)))]
    simp [Nat.mul_comm]
  rw [eq] at total
  calc
    _ ≤ _ := total
    _ ≤ (∑ _x∈D, 4*3^n)+(∑ _x∈F,4*3^n) := Nat.add_le_add
      (sum_le_sum fun x _=>bmax x) (sum_le_sum fun x _=>cmax x)
    _ = _ := by simp; ring

/-- Any ordinary cap occupying many of the interval's sites must omit
many sites of the binary ternary cube. -/
theorem cap_omissions {n : ℕ} {A : Finset ℕ} (fit : A⊆range (3^n))
    (cap : Erdos142General.APFree 3 A) :
    2^n * (A \ cube n).card ≤ 8*3^n*(cube n \ A).card := by
  have main := cover n (A \ cube n) (cube n \ A) (cube n \ A)
    (sdiff_subset.trans fit) (by
      intro y hy b hb c hc eq
      by_contra! bad
      have bb : b∈A := by simpa [hb] using bad.1
      have cc : c∈A := by simpa [hc] using bad.2
      obtain ⟨ya,yout⟩ := mem_sdiff.mp hy
      have ec := (Erdos142BohrUpper.apFree_three_iff A).mp cap ya bb cc (by omega)
      exact yout (ec ▸ hb))
  nlinarith only [main]

end Erdos142PinnedTransport
