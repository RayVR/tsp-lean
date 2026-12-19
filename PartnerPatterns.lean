import ColorPairs
import CutParityTriangle

/-!
# Six-sample patterns for a root and partner

Each child port has a color in `Fin 4`.
Each child other than the partner uses a bijection of `Fin 4`.
The root and the partner have only colors `2` and `3`, with two ports of each color.
The six color pairs give equal-weight laws for corners `1` and `2` at the root and partner.
They also give `corner 0` at each other child.
-/
namespace CutParityLaw

open Finset

noncomputable section

/-- Six base patterns for the color pairs `{0,2}`, `{0,3}`, `{1,2}`, `{1,3}`, `{0,1}`,
and `{2,3}` in that sequence. -/
private def base : Fin 6 → Pattern
  | 0 => (1, false)
  | 1 => (0, false)
  | 2 => (0, true)
  | 3 => (1, true)
  | 4 => (2, false)
  | 5 => (2, true)

/-- Six patterns for a pole with port colors `2` and `3` from `parity p`. -/
private def pole (p : Pattern) : Fin 6 → Pattern
  | 0 => p
  | 1 => (p.1, !p.2)
  | 2 => p
  | 3 => (p.1, !p.2)
  | 4 => (3, false)
  | 5 => (3, true)

private theorem base_projects :
    Projects (fun _ : Fin 6 => 1 / 6) base (corner 0) := by
  intro s b
  fin_cases s <;> cases b <;>
    simp [base, corner, Fin.sum_univ_six]

private theorem pole_projects {p : Pattern} (hp : p.1 = 0 ∨ p.1 = 1) :
    Projects (fun _ : Fin 6 => 1 / 6) (pole p) (corner (if p.1 = 1 then 1 else 2)) := by
  rcases p with ⟨s, b⟩
  dsimp only at hp ⊢
  rcases hp with rfl | rfl <;> cases b <;> intro s' b' <;>
    fin_cases s' <;> cases b' <;>
    simp [pole, corner, Fin.sum_univ_six] <;> norm_num

private theorem pole_parity (p : Pattern) (x : Fin 6) (j : Fin 4) :
    parity (pole p x) j = parity (base x) (if parity p j then 2 else 3) := by
  decide +revert

private theorem base_card (c : Fin 4) :
    (univ.filter fun x : Fin 6 => parity (base x) c = true).card = 3 := by
  decide +revert

private theorem pole_pos {p : Pattern} (hp : p.1 = 0 ∨ p.1 = 1) {x : Fin 6}
    (hx4 : x ≠ 4) (hx5 : x ≠ 5) :
    0 < corner 0 (pole p x).1 (pole p x).2 := by
  fin_cases x <;>
    first
    | exact absurd rfl hx4
    | exact absurd rfl hx5
    | (rcases hp with h | h <;> simp [pole, corner, h])

/-- A color map that agrees on internal edges gives six equal-weight patterns for the root,
partner, and other children. -/
theorem partner_patterns {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (v : I) (κ : I → Fin 4 → Fin 4)
    (p q : Pattern) (hp : p.1 = 0 ∨ p.1 = 1) (hq : q.1 = 0 ∨ q.1 = 1)
    (hbij : ∀ i, i ≠ v → Function.Bijective (κ i))
    (hr : ∀ j, κ (u j).1 (u j).2 = if parity p j then 2 else 3)
    (hv : ∀ j, κ v j = if parity q j then 2 else 3)
    (he : ∀ b, κ (e b).1.1 (e b).1.2 = κ (e b).2.1 (e b).2.2) :
    ∃ (r : Fin 6 → Pattern) (t : Fin 6 → I → Pattern) (S : Fin 6 → Finset B),
      Projects (fun _ => 1 / 6) r (corner (if p.1 = 1 then 1 else 2)) ∧
      (∀ i, Projects (fun _ => 1 / 6) (fun x => t x i)
        (corner (if i = v then (if q.1 = 1 then 1 else 2) else 0))) ∧
      (∀ b, (univ.filter fun x => b ∈ S x).card = 3) ∧
      (∀ x, (∀ j, parity (t x (u j).1) (u j).2 = parity (r x) j) ∧
        (∀ b, (parity (t x (e b).1.1) (e b).1.2 = true ↔ b ∈ S x) ∧
          (parity (t x (e b).2.1) (e b).2.2 = true ↔ b ∈ S x))) ∧
      (∀ x, x ≠ 4 → x ≠ 5 →
        0 < corner 0 (r x).1 (r x).2 ∧ ∀ i, 0 < corner 0 (t x i).1 (t x i).2) ∧
      ((∀ j, parity (r 4) j = false) ∧ (∀ j, parity (t 4 v) j = false)) ∧
      ((∀ j, parity (r 5) j = true) ∧ (∀ j, parity (t 5 v) j = true)) ∧
      (∀ i, i ≠ v → 0 < corner 0 (t 4 i).1 (t 4 i).2 ∧ 0 < corner 0 (t 5 i).1 (t 5 i).2) := by
  let r : Fin 6 → Pattern := pole p
  let t : Fin 6 → I → Pattern := fun x i =>
    if hi : i = v then pole q x
    else Cycle.reorderPattern (Equiv.ofBijective (κ i) (hbij i hi)).symm (base x)
  let S : Fin 6 → Finset B := fun x =>
    univ.filter fun b => parity (base x) (κ (e b).1.1 (e b).1.2) = true
  have hproj_r : Projects (fun _ => 1 / 6) r (corner (if p.1 = 1 then 1 else 2)) :=
    pole_projects hp
  have hproj_ord (i : I) (hi : i ≠ v) :
      Projects (fun _ => 1 / 6) (fun x => t x i) (corner 0) := by
    simpa only [t, dif_neg hi] using
      Triangles.reorder_uniform base_projects (Equiv.ofBijective (κ i) (hbij i hi)).symm
  have hproj_t (i : I) :
      Projects (fun _ => 1 / 6) (fun x => t x i)
        (corner (if i = v then (if q.1 = 1 then 1 else 2) else 0)) := by
    by_cases hi : i = v
    · simpa only [t, dif_pos hi, if_pos hi] using pole_projects hq
    · simpa only [if_neg hi] using hproj_ord i hi
  have ht_parity (x : Fin 6) (i : I) (j : Fin 4) :
      parity (t x i) j = parity (base x) (κ i j) := by
    by_cases hi : i = v
    · subst hi
      simpa only [t, ↓reduceDIte, hv j] using pole_parity q x j
    · let ρ := Equiv.ofBijective (κ i) (hbij i hi)
      have h := Cycle.reorderPattern_parity ρ.symm (base x) (ρ j)
      rw [Equiv.symm_apply_apply] at h
      simpa only [t, dif_neg hi, ρ, Equiv.ofBijective_apply] using h
  have hpos_ord (i : I) (hi : i ≠ v) (x : Fin 6) : 0 < corner 0 (t x i).1 (t x i).2 := by
    have hle : (1 / 6 : ℝ) ≤ ∑ y : Fin 6, if t y i = t x i then (1 / 6 : ℝ) else 0 := by
      simpa only [↓reduceIte] using
        single_le_sum (f := fun y : Fin 6 => if t y i = t x i then (1 / 6 : ℝ) else 0)
          (fun y _ => by dsimp only; split <;> norm_num) (mem_univ x)
    have heq := hproj_ord i hi (t x i).1 (t x i).2
    linarith
  refine ⟨r, t, S, hproj_r, hproj_t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    simpa only [S, mem_filter, mem_univ, true_and] using base_card (κ (e b).1.1 (e b).1.2)
  · intro x
    refine ⟨fun j => ?_, fun b => ?_⟩
    · rw [ht_parity, hr j]
      exact (pole_parity p x j).symm
    · simp only [ht_parity, S, mem_filter, mem_univ, true_and, he b, and_self]
  · intro x hx4 hx5
    refine ⟨pole_pos hp hx4 hx5, fun i => ?_⟩
    by_cases hi : i = v
    · subst hi
      simpa only [t, ↓reduceDIte] using pole_pos hq hx4 hx5
    · exact hpos_ord i hi x
  · exact ⟨fun j => by simp [r, pole, parity, stateBit, baseBit],
      fun j => by simp [t, pole, parity, stateBit, baseBit]⟩
  · exact ⟨fun j => by simp [r, pole, parity, stateBit, baseBit],
      fun j => by simp [t, pole, parity, stateBit, baseBit]⟩
  · exact fun i hi => ⟨hpos_ord i hi 4, hpos_ord i hi 5⟩

#print axioms partner_patterns

end
end CutParityLaw
