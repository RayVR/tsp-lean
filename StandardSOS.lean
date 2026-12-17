import SAEquivalence
import FullOrder

/-!
The standard sum-of-squares relaxation uses one variable for each unordered edge.
An ordered witness gives an unordered witness by restriction to canonical edges.
-/

namespace StandardSOS

open Finset Localizing StandardSA SubtourSquares

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The unordered edges incident to vertex `i`. -/
def incidentEdges (i : V) : Finset (Edge V) :=
  univ.filter fun e : Edge V => e.1.1 = i ∨ e.1.2 = i

/-- The unordered edges across the cut `f`. -/
def cutEdges (f : V → Bool) : Finset (Edge V) :=
  univ.filter fun e : Edge V => f e.1.1 ≠ f e.1.2

/-- The linear subtour residual for cut `f` on unordered edge moments. -/
def subtourResidual (y : Finset (Edge V) → ℝ) (f : V → Bool) : Finset (Edge V) → ℝ :=
  linearResidual y (-2) (cutEdges f) fun _ => 1

/-- The standard order-`r` sum-of-squares system for symmetric TSP on unordered edges. -/
structure Feasible (r : ℕ) (y : Finset (Edge V) → ℝ) : Prop where
  normalized : y ∅ = 1
  truncated : ∀ S : Finset (Edge V), 2 * r < S.card → y S = 0
  psd : PSD r y
  lower_box_psd : ∀ e : Edge V, PSD (r - 1) fun U => y (insert e U)
  upper_box_psd : ∀ e : Edge V, PSD (r - 1) fun U => y U - y (insert e U)
  subtour_psd : ∀ f : V → Bool, (∃ a b : V, f a ≠ f b) →
    PSD (r - 1) (subtourResidual y f)
  degree : ∀ S : Finset (Edge V), S.card ≤ 2 * r - 1 → ∀ i : V,
    ∑ e ∈ incidentEdges i, y (insert e S) = 2 * y S

/-- Limit ordered moments to canonical edges through degree `2 * r`. -/
def ofOrdered (r : ℕ) (m : Finset (V × V) → ℝ) (S : Finset (Edge V)) : ℝ :=
  if S.card ≤ 2 * r then m (S.image ordered) else 0

/-- The row sum has one term for each unordered edge at the vertex. -/
theorem sum_incidentEdges {g : V × V → ℝ} {i : V}
    (hsymm : ∀ j : V, g (j, i) = g (i, j)) (hdiag : g (i, i) = 0) :
    ∑ e ∈ incidentEdges i, g (ordered e) = ∑ j : V, g (i, j) := by
  rw [← sum_filter_add_sum_filter_not (incidentEdges i) fun e => e.1.1 = i]
  rw [← sum_filter_add_sum_filter_not (univ : Finset V) fun j => i < j]
  rw [← sum_filter_add_sum_filter_not (univ.filter fun j => ¬ i < j) fun j => j < i]
  have hdiagSum :
      ∑ j ∈ (univ.filter fun j : V => ¬ i < j).filter (fun j => ¬ j < i), g (i, j) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    simp only [mem_filter, mem_univ, true_and] at hj
    have heq : j = i := le_antisymm (le_of_not_gt hj.1) (le_of_not_gt hj.2)
    subst j
    exact hdiag
  have hgt :
      ∑ e ∈ (incidentEdges i).filter (fun e => e.1.1 = i), g (ordered e) =
        ∑ j ∈ univ.filter fun j : V => i < j, g (i, j) := by
    refine sum_bij (fun e _ => e.1.2) ?_ ?_ ?_ ?_
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      simpa [he.2] using e.2
    · intro e₁ he₁ e₂ he₂ hEq
      simp only [mem_filter] at he₁ he₂
      apply Subtype.ext
      exact Prod.ext (he₁.2.trans he₂.2.symm) hEq
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      refine ⟨⟨(i, j), hj⟩, ?_, rfl⟩
      simp [incidentEdges]
    · intro e he
      simp only [mem_filter] at he
      rcases e with ⟨⟨u, v⟩, huv⟩
      simp only at he
      have hu : u = i := he.2
      subst hu
      rfl
  have hlt :
      ∑ e ∈ (incidentEdges i).filter (fun e => ¬ e.1.1 = i), g (ordered e) =
        ∑ j ∈ (univ.filter fun j : V => ¬ i < j).filter (fun j => j < i), g (i, j) := by
    refine sum_bij (fun e _ => e.1.1) ?_ ?_ ?_ ?_
    · intro e he
      simp only [mem_filter, incidentEdges, mem_univ, true_and] at he ⊢
      have he2 : e.1.2 = i := he.1.resolve_left he.2
      have hji : e.1.1 < i := by simpa [he2] using e.2
      exact ⟨not_lt_of_gt hji, hji⟩
    · intro e₁ he₁ e₂ he₂ hEq
      simp only [mem_filter, incidentEdges, mem_univ, true_and] at he₁ he₂
      have h1 : e₁.1.2 = i := he₁.1.resolve_left he₁.2
      have h2 : e₂.1.2 = i := he₂.1.resolve_left he₂.2
      apply Subtype.ext
      exact Prod.ext hEq (h1.trans h2.symm)
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      refine ⟨⟨(j, i), hj.2⟩, ?_, rfl⟩
      simp [incidentEdges, hj.2.ne]
    · intro e he
      simp only [mem_filter, incidentEdges, mem_univ, true_and] at he
      have he2 : e.1.2 = i := he.1.resolve_left he.2
      rcases e with ⟨⟨u, v⟩, huv⟩
      simp only at he2
      subst he2
      exact hsymm u
  rw [hgt, hlt, hdiagSum, add_zero]

/-- Two directions of equal weight give one term for each edge of a cut. -/
theorem sum_cutEdges_double {f : V → Bool} {g : V × V → ℝ}
    (hsymm : ∀ u v : V, g (u, v) = g (v, u)) :
    ∑ p ∈ SubtourSquares.cutEdges f, (1 / 2 : ℝ) * g p =
      ∑ e ∈ StandardSOS.cutEdges f, g (ordered e) := by
  rw [← mul_sum]
  rw [← sum_filter_add_sum_filter_not (SubtourSquares.cutEdges f) fun p => p.1 < p.2]
  have hlt :
      ∑ e ∈ StandardSOS.cutEdges f, g (ordered e) =
        ∑ p ∈ (SubtourSquares.cutEdges f).filter fun p => p.1 < p.2, g p := by
    refine sum_bij (fun e _ => ordered e) ?_ ?_ ?_ ?_
    · intro e he
      simp only [StandardSOS.cutEdges, SubtourSquares.cutEdges, mem_filter, mem_univ,
        true_and] at he ⊢
      exact ⟨he, e.2⟩
    · intro e₁ _ e₂ _ hEq
      exact ordered_injective hEq
    · intro p hp
      simp only [SubtourSquares.cutEdges, mem_filter, mem_univ, true_and] at hp
      refine ⟨⟨p, hp.2⟩, ?_, rfl⟩
      simp [StandardSOS.cutEdges, hp.1]
    · intro _ _
      rfl
  have hgt :
      ∑ e ∈ StandardSOS.cutEdges f, g (ordered e) =
        ∑ p ∈ (SubtourSquares.cutEdges f).filter fun p => ¬ p.1 < p.2, g p := by
    refine sum_bij (fun e _ => (e.1.2, e.1.1)) ?_ ?_ ?_ ?_
    · intro e he
      simp only [StandardSOS.cutEdges, SubtourSquares.cutEdges, mem_filter, mem_univ,
        true_and] at he ⊢
      exact ⟨he.symm, not_lt_of_gt e.2⟩
    · intro e₁ _ e₂ _ hEq
      rcases e₁ with ⟨⟨u₁, v₁⟩, h₁⟩
      rcases e₂ with ⟨⟨u₂, v₂⟩, h₂⟩
      simp only [Prod.mk.injEq] at hEq
      exact Subtype.ext (Prod.ext hEq.2 hEq.1)
    · intro p hp
      simp only [SubtourSquares.cutEdges, mem_filter, mem_univ, true_and] at hp
      have hne : p.1 ≠ p.2 := fun heq => hp.1 (congrArg f heq)
      have hji : p.2 < p.1 := lt_of_le_of_ne (le_of_not_gt hp.2) hne.symm
      refine ⟨⟨(p.2, p.1), hji⟩, ?_, by rcases p with ⟨u, v⟩; rfl⟩
      simp [StandardSOS.cutEdges, hp.1.symm]
    · intro e _
      exact hsymm e.1.1 e.1.2
  rw [← hlt, ← hgt]
  ring

private theorem psd_ofOrdered {d r : ℕ} (hb : r ≤ d+1) {m : Finset (V × V) → ℝ} (h : SubtourSOS d m) :
    PSD r (ofOrdered r m) := by
  intro T _ S c hS
  have hS' : ∀ i : T, ((S i).image ordered).card ≤ d + 1 := fun i => by
    rw [card_image_of_injective _ ordered_injective]
    exact (hS i).trans hb
  have hpsd := h.psd T (fun i => (S i).image ordered) c hS'
  have hEq :
      (∑ i : T, ∑ j : T, c i * c j * m ((S i).image ordered ∪ (S j).image ordered)) =
        ∑ i : T, ∑ j : T, c i * c j * ofOrdered r m (S i ∪ S j) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hcard : (S i ∪ S j).card ≤ 2 * r := by
      have hu := card_union_le (S i) (S j)
      have hi := hS i
      have hj := hS j
      omega
    rw [ofOrdered, if_pos hcard, image_union]
  rwa [hEq] at hpsd

private theorem subtour_psd_ofOrdered {d r : ℕ} (hr : 1 ≤ r) (hb : r ≤ d+1) {m : Finset (V × V) → ℝ}
    (h : SubtourSOS d m) (f : V → Bool) (hf : ∃ a b : V, f a ≠ f b) :
    PSD (r - 1) (StandardSOS.subtourResidual (ofOrdered r m) f) := by
  intro T _ S c hS
  have hS' : ∀ i : T, ((S i).image ordered).card ≤ d := fun i => by
    rw [card_image_of_injective _ ordered_injective]
    have hi := hS i
    omega
  have hpsd := h.subtour_psd f hf T (fun i => (S i).image ordered) c hS'
  have hEq :
      (∑ i : T, ∑ j : T,
          c i * c j *
            SubtourSquares.subtourResidual m f ((S i).image ordered ∪ (S j).image ordered)) =
        ∑ i : T, ∑ j : T,
          c i * c j * StandardSOS.subtourResidual (ofOrdered r m) f (S i ∪ S j) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    congr 1
    let W := S i ∪ S j
    have hW : W.card ≤ 2 * r - 2 := by
      have hu : W.card ≤ (S i).card + (S j).card := card_union_le (S i) (S j)
      have hi := hS i
      have hj := hS j
      omega
    have hUcard : (W.image ordered).card ≤ 2 * d := by
      rw [card_image_of_injective _ ordered_injective]
      omega
    rw [← image_union]
    unfold SubtourSquares.subtourResidual StandardSOS.subtourResidual linearResidual
    rw [ofOrdered, if_pos (by omega : W.card ≤ 2 * r)]
    congr 1
    have hterm :
        ∑ e ∈ StandardSOS.cutEdges f, 1 * ofOrdered r m (insert e W) =
          ∑ e ∈ StandardSOS.cutEdges f, m (insert (ordered e) (W.image ordered)) := by
      refine sum_congr rfl fun e _ => ?_
      have hins : (insert e W).card ≤ 2 * r := by
        have hc := card_insert_le e W
        omega
      rw [one_mul, ofOrdered, if_pos hins, image_insert]
    rw [hterm]
    exact sum_cutEdges_double fun u v => h.symm (W.image ordered) hUcard u v
  rwa [hEq] at hpsd

/-- An ordered witness gives all standard orders through its full moment order. -/
theorem of_subtourSOS {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hb : r ≤ d+1)
    {m : Finset (V × V) → ℝ} (h : SubtourSOS d m) :
    Feasible r (ofOrdered r m) := by
  have hpsd : PSD r (ofOrdered r m) := psd_ofOrdered hb h
  have hpsdSucc : PSD ((r - 1) + 1) (ofOrdered r m) := by
    rwa [Nat.sub_add_cancel hr]
  refine {
    normalized := by simp [ofOrdered, h.norm]
    truncated := fun S hS => by simp [ofOrdered, not_le.mpr hS]
    psd := hpsd
    lower_box_psd := fun e => psd_insert hpsdSucc e
    upper_box_psd := fun e => psd_sub_insert hpsdSucc e
    subtour_psd := fun f hf => subtour_psd_ofOrdered hr hb h f hf
    degree := fun S hS i => by
      have hScard : S.card ≤ 2 * r := by omega
      have hUcard : (S.image ordered).card ≤ 2 * d + 1 := by
        rw [card_image_of_injective _ ordered_injective]
        omega
      rw [ofOrdered, if_pos hScard]
      have hsum :
          ∑ e ∈ incidentEdges i, ofOrdered r m (insert e S) =
            ∑ e ∈ incidentEdges i, m (insert (ordered e) (S.image ordered)) := by
        refine sum_congr rfl fun e _ => ?_
        have hins : (insert e S).card ≤ 2 * r := by
          have hc := card_insert_le e S
          omega
        rw [ofOrdered, if_pos hins, image_insert]
      rw [hsum]
      rw [sum_incidentEdges (g := fun p => m (insert p (S.image ordered)))
        (fun j => FullOrder.symm_full hd h (S.image ordered) hUcard j i)
        (FullOrder.diag_full h (S.image ordered) hUcard i)]
      exact FullOrder.row_sum_full hd h (S.image ordered) hUcard i }

/-- The canonical pullback keeps each projected edge value. -/
theorem projection_ofOrdered {d r : ℕ} (hr : 1 ≤ r) {m : Finset (V × V) → ℝ}
    (h : SubtourSOS d m) (i j : V) :
    StandardSA.projection (ofOrdered r m) i j = m {(i, j)} := by
  have h1 : 1 ≤ 2 * r := by omega
  by_cases hij : i < j
  · simp [StandardSA.projection, value, hij, LiteralLifting.eval, ofOrdered, h1, ordered]
  · by_cases hji : j < i
    · have hsymm : m {(j, i)} = m {(i, j)} := by
        simpa using h.symm ∅ (by simp) j i
      simpa [StandardSA.projection, value, hij, hji, LiteralLifting.eval, ofOrdered,
        h1, ordered] using hsymm
    · have heq : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      have hdiag : m {(i, i)} = 0 := by
        simpa using h.diag ∅ (by simp) i
      simp [StandardSA.projection, value, hdiag]

/-- The canonical pullback keeps each linear TSP objective. -/
theorem objective_ofOrdered {d r : ℕ} (hr : 1 ≤ r) {m : Finset (V × V) → ℝ}
    (h : SubtourSOS d m) (c : V → V → ℝ) :
    StandardSA.objective c (StandardSA.projection (ofOrdered r m)) =
      StandardSA.objective c fun i j => m {(i, j)} := by
  apply congrArg (StandardSA.objective c)
  funext i j
  exact projection_ofOrdered hr h i j

#print axioms of_subtourSOS
#print axioms projection_ofOrdered
#print axioms objective_ofOrdered

end

end StandardSOS
