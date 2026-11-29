import Erdos142BoxPacking

/-! Rectangular compatibility of maximal runs in progression-free sets. -/
namespace Erdos142RunCompatibility
open Erdos142BoxPacking

/-- Every occupied point belongs to a complete translated run of `q` sites. -/
def Runs {G : Type*} [AddCommGroup G] (q : ℕ) (A : Set G) (d : G) : Prop :=
  ∀ x∈A, ∃ s : Fin q, ∀ j : Fin q, x+((j.val:ℤ)-s.val) • d∈A

private def Window (P : ℤ → ℤ → Prop) (q : ℕ) (x y u v : ℤ) :=
  ∀ j : Fin q, P (x+(j.val:ℤ)*u) (y+(j.val:ℤ)*v)

private def RunAt (P : ℤ → ℤ → Prop) (q : ℕ) (x y u v : ℤ) :=
  P x y → ∃ s : Fin q, ∀ j : Fin q, P (x+((j.val:ℤ)-s.val)*u) (y+((j.val:ℤ)-s.val)*v)

private def Aligned (P : ℤ → ℤ → Prop) (q : ℕ) :=
  ∃ s : Fin q, ∀ i j : Fin q, P i.val ((j.val:ℤ)-s.val)

/-- Horizontal and vertical contacts used by the finite four-term certificate. -/
def horizontalContacts : Finset (ℤ×ℤ) := {(0,-1),(0,1),(0,2),(1,-1),(1,1),(2,1)}
def verticalContacts : Finset (ℤ×ℤ) := {(-1,-1),(-1,1),(0,0),(1,0),(2,0)}

private theorem rule_four (P : ℤ → ℤ → Prop) (start : Window P 3 0 0 1 0)
    (hor : ∀ i j, (i,j)∈horizontalContacts → RunAt P 3 i j 1 0)
    (ver : ∀ i j, (i,j)∈verticalContacts → RunAt P 3 i j 0 1)
    (bar : ∀ i j u v : ℤ, (u=1 ∧ v=0 ∨ u=1 ∧ v=1 ∨ u= -1 ∧ v=1) → ¬ Window P 4 i j u v) :
    Aligned P 3 := by
  have a₁ := bar (-1) 0 1 0 (by decide)
  have a₂ := bar 2 (-1) (-1) 1 (by decide)
  have a₃ := bar (-1) (-2) 1 1 (by decide)
  have a₄ := bar 0 (-2) 1 1 (by decide)
  have r₁ := hor 0 (-1) (by decide)
  have r₂ := hor 0 1 (by decide)
  have r₃ := hor 0 2 (by decide)
  have r₄ := hor 1 (-1) (by decide)
  have r₅ := hor 1 1 (by decide)
  have r₆ := hor 2 1 (by decide)
  have r₇ := ver (-1) (-1) (by decide)
  have r₈ := ver (-1) 1 (by decide)
  have r₉ := ver 0 0 (by decide)
  have r₁₀ := ver 1 0 (by decide)
  have r₁₁ := ver 2 0 (by decide)
  clear hor ver bar
  norm_num [Aligned,RunAt,Window,Fin.forall_fin_succ,Fin.exists_fin_succ] at *
  classical
  grind (splits := 100) only

private def chart {G : Type*} [AddCommGroup G] (A : Set G) (x h g : G) (i j : ℤ) : Prop :=
  x+i • h+j • g ∈ A

private theorem transport {G : Type*} [AddCommGroup G] (x h g : G) (i j u v t : ℤ) :
    (x+i • h+j • g)+t • (u • h+v • g) = x+(i+t*u) • h+(j+t*v) • g := by
  simp only [smul_add,smul_smul,add_zsmul]; abel

private theorem avoid_chart {G : Type*} [AddCommGroup G] {A : Set G} {q : ℕ} (x h g : G)
    (free : Avoids q A) (i j u v : ℤ) (nz : u • h + v • g ≠ 0) : ¬ Window (chart A x h g) (q+1) i j u v := by
  intro hit
  apply nz (free (x+i • h+j • g) (u • h+v • g) ?_)
  intro n hn
  rw [transport]
  exact hit ⟨n,by omega⟩

/-- Pointwise version of complete runs, permitting missing vertices. -/
def Covered {G : Type*} [AddCommGroup G] (q : ℕ) (A : Set G) (d x : G) : Prop :=
  ∃ s : Fin q, ∀ j : Fin q, x+((j.val:ℤ)-s.val) • d∈A

/-- Only eleven translated positions are needed to force the box. -/
theorem four_local {G : Type*} [AddCommGroup G] {A : Set G} (free : Avoids 3 A) (x h g : G)
    (nh : h≠0) (ne : h≠g) (no : h≠-g)
    (rh : ∀ i j : ℤ, (i,j)∈horizontalContacts → x+i • h+j • g∈A → Covered 3 A h (x+i • h+j • g))
    (rg : ∀ i j : ℤ, (i,j)∈verticalContacts → x+i • h+j • g∈A → Covered 3 A g (x+i • h+j • g))
    (start : ∀ i : Fin 3, x+(i.val:ℤ) • h∈A) :
    ∃ s : Fin 3, ∀ i j : Fin 3, x+(i.val:ℤ) • h + ((j.val:ℤ)-s.val) • g ∈ A := by
  apply rule_four (chart A x h g)
  · intro i
    simpa [chart] using start i
  · intro i j mem hx
    obtain ⟨s,hs⟩ := rh i j mem hx
    exact ⟨s,fun n => by simpa [chart,add_zsmul,add_assoc,add_left_comm,add_comm] using hs n⟩
  · intro i j mem hx
    obtain ⟨s,hs⟩ := rg i j mem hx
    exact ⟨s,fun n => by simpa [chart,add_zsmul,add_assoc,add_left_comm,add_comm] using hs n⟩
  · intro i j u v uv
    apply avoid_chart x h g free i j u v
    rcases uv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa using nh
    · simpa using (show h+g≠0 from fun eq => no (eq_neg_of_add_eq_zero_left eq))
    · simpa using (show -h+g≠0 from fun eq => ne (neg_add_eq_zero.mp eq))

/-- A complete horizontal three-site run in a four-progression-free source
belongs to a full three-by-three box whenever both axes have perfect runs.
The two steps may have arbitrary arithmetic dependencies other than equality
or opposition. -/
theorem four {G : Type*} [AddCommGroup G] {A : Set G} (free : Avoids 3 A) (x h g : G)
    (nh : h≠0) (ne : h≠g) (no : h≠-g) (rh : Runs 3 A h) (rg : Runs 3 A g)
    (start : ∀ i : Fin 3, x+(i.val:ℤ) • h∈A) :
    ∃ s : Fin 3, ∀ i j : Fin 3, x+(i.val:ℤ) • h + ((j.val:ℤ)-s.val) • g ∈ A :=
  four_local free x h g nh ne no (fun _ _ _ => rh _) (fun _ _ _ => rg _) start

end Erdos142RunCompatibility
