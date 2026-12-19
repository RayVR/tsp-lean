import PentBase

/-!
# Edge budget for the pentagon walk

Each pentagon side obeys the four-thirds bound from `path_bound`.
All other edges obey the bound from `mixed_edge_bound`.
-/

namespace SquareAxes.Pent

open Finset FractionalCuts TourCertificate

variable {I T V : Type} [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {p : Fin 5 → V}
    {x : V → V → ℝ} {a : I → Bool}
    {D : V ⊕ Fin 4 → Bool} {M : I → Bool}
variable [Fintype I] [DecidableEq I] [Fintype T]

private lemma walk_side
    (h : OnePentagon v t p x)
    (L : Selection (squares v) (expand p x) a)
    (D : V ⊕ Fin 4 → Bool) (M : I → Bool) (z : Bool) (i : Fin 5) :
    walk L t D M z (p i) (p (i + 1)) = path p D (p i) (p (i + 1)) := by
  have hv : (Sum.inl (p i) : V ⊕ Fin 4) ∉ Set.range (squares v) := by
    rintro ⟨q, hq⟩
    exact h.square_ne q i (Sum.inl.inj hq)
  have ht : p i ∉ Set.range t := by
    rintro ⟨q, hq⟩
    exact h.tri_ne q i hq
  have h1 : L.walk D M z (.inl (p i)) (.inl (p (i + 1))) = 0 := by
    rw [L.walk_outside z D M (.inl (p i)) hv (.inl (p (i + 1)))]
    have hlt : ¬ (1 ≤ expand p x (.inl (p i)) (.inl (p (i + 1)))) := by
      rw [h.unit_iff, h.pent i]
      norm_num
    exact if_neg hlt
  have h2 : triWalk t (D ∘ Sum.inl) (p i) (p (i + 1)) = 0 :=
    Finset.sum_eq_zero_iff.mp (triWalk_outside (D ∘ Sum.inl) ht) (p (i + 1)) (mem_univ _)
  rw [walk, h1, h2, zero_add, zero_add]

private lemma walk_bound_side {J : Type} [Fintype J]
    {E : J → V ⊕ Fin 4 → Bool} {N : J → I → Bool}
    (h : OnePentagon v t p x)
    (hw : Law (squares v) (expand p x) a E N)
    (L : Selection (squares v) (expand p x) a) (i : Fin 5) :
    3 * (((∑ z : J × Bool, walk L t (E z.1) (N z.1) z.2 (p i) (p (i + 1)) : ℕ) : ℝ)) ≤
      4 * Fintype.card (J × Bool) * x (p i) (p (i + 1)) := by
  have heq : (∑ z : J × Bool, walk L t (E z.1) (N z.1) z.2 (p i) (p (i + 1))) =
      ∑ z : J × Bool, path p (E z.1) (p i) (p (i + 1)) :=
    Finset.sum_congr rfl fun z _ => walk_side h L (E z.1) (N z.1) z.2 i
  rw [heq, h.pent i]
  have hb : ((3 * (∑ z : J × Bool, path p (E z.1) (p i) (p (i + 1))) : ℕ) : ℝ) ≤
      ((2 * Fintype.card (J × Bool) : ℕ) : ℝ) := by
    exact_mod_cast path_bound h.inj E hw.freq i
  push_cast at hb ⊢
  linarith

theorem walk_bound {J : Type} [Fintype J]
    {E : J → V ⊕ Fin 4 → Bool} {N : J → I → Bool}
    (h : OnePentagon v t p x)
    (hy : Mixed (squares v) (triangles t p) (expand p x))
    (hw : Law (squares v) (expand p x) a E N)
    (L : Selection (squares v) (expand p x) a) (ht : ∀ i, L.r i = i → Tuned L E i)
    (u w : V) :
    3 * (((∑ z : J × Bool, walk L t (E z.1) (N z.1) z.2 u w : ℕ) : ℝ)) ≤
      4 * Fintype.card (J × Bool) * x u w := by
  by_cases hs : ∃ i : Fin 5, (u = p i ∧ w = p (i + 1)) ∨ (u = p (i + 1) ∧ w = p i)
  · rcases hs with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact walk_bound_side h hw L i
    · have hsym : (∑ z : J × Bool, walk L t (E z.1) (N z.1) z.2 (p (i + 1)) (p i)) =
          ∑ z : J × Bool, walk L t (E z.1) (N z.1) z.2 (p i) (p (i + 1)) :=
        Finset.sum_congr rfl fun z _ =>
          walk_symm hy L (hw.valid z.1) z.2 (p (i + 1)) (p i)
      rw [hsym, h.feasible.symm]
      exact walk_bound_side h hw L i
  · have hle : (∑ z : J × Bool, walk L t (E z.1) (N z.1) z.2 u w) ≤
        ∑ z : J × Bool,
          L.mixedWalk (triangles t p) (E z.1) (N z.1) z.2 (.inl u) (.inl w) := by
      refine Finset.sum_le_sum fun z _ => ?_
      have hoff : path p (E z.1) u w = 0 :=
        path_off (fun i hi => hs ⟨i, hi⟩) (E z.1)
      rw [walk, hoff, add_zero, Selection.mixedWalk, tri_split]
      omega
    have hleR : ((∑ z : J × Bool, walk L t (E z.1) (N z.1) z.2 u w : ℕ) : ℝ) ≤
        ((∑ z : J × Bool,
          L.mixedWalk (triangles t p) (E z.1) (N z.1) z.2 (.inl u) (.inl w) : ℕ) : ℝ) := by
      exact_mod_cast hle
    have hmb := hw.mixed_edge_bound hy L ht (.inl u) (.inl w)
    have hexp : expand p x (.inl u) (.inl w) ≤ x u w := by
      simp only [expand]
      have hnn : (0 : ℝ) ≤ (removed p u w : ℝ) / 2 := by positivity
      linarith
    have hcard : (0 : ℝ) ≤ 4 * (Fintype.card (J × Bool) : ℝ) := by positivity
    have hmul : 4 * (Fintype.card (J × Bool) : ℝ) * expand p x (.inl u) (.inl w) ≤
        4 * (Fintype.card (J × Bool) : ℝ) * x u w :=
      mul_le_mul_of_nonneg_left hexp hcard
    linarith

#print axioms walk_bound

end SquareAxes.Pent
