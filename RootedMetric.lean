import TightEdges
import ShoreTour

/-!
# Metric tours from a rooted terminal graph

A `Terminal` graph on all vertices other than the root gives a metric tour bound.
The cost of the four root edges decreases this bound.
-/

namespace CutParityLaw

open Finset RailBridge TSPRealTours FractionalCuts

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype E]

omit [Nontrivial V] in
/-- A bijection restores the actual edge copies. Only the order of the two
ends of a root edge can change. -/
theorem root_labels (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (o : V)
    (p : Fin 4 ≃ ↥(rim g (univ.erase o))) :
    let S := univ.erase o
    let G := close (core g S) (near g S ∘ p)
    ∃ (b : Option ↥S → V) (d : (↥(body g S) ⊕ Fin 4) ≃ E),
      Function.Surjective b ∧ (∀ e, d (.inl e) = e.val) ∧ (∀ j, d (.inr j) = (p j).val) ∧
      ∀ e, ((g (d e)).1 = b (G e).1 ∧ (g (d e)).2 = b (G e).2) ∨
        ((g (d e)).1 = b (G e).2 ∧ (g (d e)).2 = b (G e).1) := by
  classical
  intro S G
  let b : Option ↥S → V
    | none => o
    | some v => v.1
  have hb : Function.Surjective b := by
    intro v
    by_cases hv : v = o
    · exact ⟨none,hv.symm⟩
    exact ⟨some ⟨v,by simp [S,hv]⟩,rfl⟩
  have h (e : E) : e ∈ rim g S ↔ e ∉ body g S := by
    by_cases h₁ : (g e).1 = o <;> by_cases h₂ : (g e).2 = o
    · exact (hl e (h₁.trans h₂.symm)).elim
    all_goals simp [S,h₁,h₂]
  let d := (Equiv.sumCongr (Equiv.refl ↥(body g S))
    (p.trans (Equiv.subtypeEquivRight h))).trans (Equiv.sumCompl (· ∈ body g S))
  refine ⟨b,d,hb,fun _ => rfl,fun _ => rfl,?_⟩
  rintro (e|j)
  · exact .inl ⟨rfl,rfl⟩
  have hh := (mem_rim _).mp (p j).property
  by_cases he : (g (p j)).1 ∈ S
  · have hout : (g (p j)).2 ∉ S := fun hin => hh (iff_of_true he hin)
    exact .inl ⟨(near_left (p j) he).symm,show (g (p j)).2 = o by simpa [S] using hout⟩
  have hin : (g (p j)).2 ∈ S := by tauto
  exact .inr ⟨show (g (p j)).1 = o by simpa [S] using he,(near_right (p j) hin).symm⟩

omit [Nontrivial V] in
/-- Restore the root and preserve the objective and the cost of each root edge.
The vertex map does not depend on the metric. -/
theorem root_prices (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (o : V)
    (p : Fin 4 ≃ ↥(rim g (univ.erase o))) :
    let S := univ.erase o
    let a := near g S ∘ p
    let G := close (core g S) a
    ∃ b : Option ↥S → V, Function.Surjective b ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
        objective c (graphPoint 4 (fun e => (b (G e).1,b (G e).2))) = objective c (graphPoint 4 g) ∧
        (∀ j, c (b (some (a j))) (b none) = c (g (p j)).1 (g (p j)).2) ∧
        (∑ j, c (b (some (a j))) (b none)) =
          ∑ e, if (g e).1 = o ∨ (g e).2 = o then c (g e).1 (g e).2 else 0 := by
  classical
  intro S a G
  obtain ⟨b,d,hb,_,hd,hg⟩ := root_labels g hl o p
  refine ⟨b,hb,?_⟩
  intro c hsym
  let w (e : E) := c (g e).1 (g e).2
  have he (e) : c (b (G e).1) (b (G e).2) = w (d e) := by
    unfold w
    rcases hg e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
    exact hsym _ _
  have hnear (j) : c (b (some (a j))) (b none) = w (p j) := (he (.inr j)).trans (by rw [hd])
  refine ⟨?_,hnear,?_⟩
  · rw [graphPoint_cost 4 _ c hsym,graphPoint_cost 4 g c hsym]
    simp_rw [he]
    rw [Equiv.sum_comp d w]
  simp_rw [hnear]
  rw [Equiv.sum_comp p (fun e : ↥(rim g S) => w e.val),
    ← sum_subtype (rim g S) (fun _ => Iff.rfl), ← sum_filter]
  congr 1
  ext e
  by_cases h₁ : (g e).1 = o <;> by_cases h₂ : (g e).2 = o
  · exact (hl e (h₁.trans h₂.symm)).elim
  all_goals simp [S,h₁,h₂]

/-- A `Terminal` graph on the complement of one root gives the metric tour bound. -/
theorem terminal_rooted_four_thirds (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (o : V)
    (h : ∃ p : Fin 4 ≃ ↥(rim g (univ.erase o)),
      Terminal (core g (univ.erase o)) (near g (univ.erase o) ∘ p))
    (r : V) (c : V → V → ℝ)
    (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3) * objective c (graphPoint 4 g) -
        (1 / 6) * ∑ e, if (g e).1 = o ∨ (g e).2 = o
          then c (g e).1 (g e).2 else 0 := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨b,hb,he⟩ := root_prices g hl o p
  obtain ⟨l,hL,hcost⟩ := hp.four_thirds b hb r c hsym hz ht
  obtain ⟨ho,_,hr⟩ := he c hsym
  exact ⟨l,hL,hcost.trans_eq (by rw [ho,hr])⟩

/-- Each ordered shore gets the same tour bound from `terminal_rooted_four_thirds`. -/
theorem OrderedShore.rooted_four_thirds (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (o : V)
    (h : OrderedShore g (univ.erase o)) (r : V) (c : V → V → ℝ)
    (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3) * objective c (graphPoint 4 g) -
        (1 / 6) * ∑ e, if (g e).1 = o ∨ (g e).2 = o
          then c (g e).1 (g e).2 else 0 :=
  let ⟨p, hp⟩ := h
  terminal_rooted_four_thirds g hl o ⟨p, hp.terminal⟩ r c hsym hz ht

/-- One root has an incident price equal to or above the mean. -/
theorem exists_root_price (g : E → V × V) (c : V → V → ℝ)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hsym : ∀ i j, c i j = c j i) :
    ∃ o : V, 4 * objective c (graphPoint 4 g) / Fintype.card V ≤
      ∑ e, if (g e).1 = o ∨ (g e).2 = o then c (g e).1 (g e).2 else 0 := by
  classical
  let w (e : E) := c (g e).1 (g e).2
  let q (o : V) := ∑ e, if (g e).1 = o ∨ (g e).2 = o then w e else 0
  have hsum : ∑ o, q o = 2 * ∑ e, w e := by
    unfold q
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro e _
    have he : ({(g e).1, (g e).2} : Finset V).card = 2 := card_pair (hl e)
    calc
      (∑ o, if (g e).1 = o ∨ (g e).2 = o then w e else 0) =
          ∑ o ∈ ({(g e).1, (g e).2} : Finset V), w e := by
        rw [← sum_filter]
        apply sum_congr
        · ext o
          simp [eq_comm, or_comm]
        · intros
          rfl
      _ = 2 * w e := by simp [he]
  have hobj : 4 * objective c (graphPoint 4 g) = 2 * ∑ e, w e := by
    rw [graphPoint_cost 4 g c hsym]
    change 4 * ((2 / (4 : ℝ)) * ∑ e, w e) = _
    ring
  by_contra! hn
  have hnq (o : V) : q o < 4 * objective c (graphPoint 4 g) / Fintype.card V := by
    simpa [q, w] using hn o
  have hlt : (∑ o, q o) < ∑ _o : V,
      4 * objective c (graphPoint 4 g) / Fintype.card V := by
    exact sum_lt_sum (fun o _ => (hnq o).le)
      ⟨Classical.choice inferInstance, mem_univ _, hnq _⟩
  rw [hsum, ← hobj] at hlt
  have hcard : (0 : ℝ) < Fintype.card V := by positivity
  simp only [sum_const, nsmul_eq_mul] at hlt
  rw [card_univ] at hlt
  have hcard' : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hcard
  have hcancel : (Fintype.card V : ℝ) * (Fintype.card V : ℝ)⁻¹ = 1 :=
    mul_inv_cancel₀ hcard'
  have heq : (Fintype.card V : ℝ) *
      ((4 * objective c (graphPoint 4 g)) * (Fintype.card V : ℝ)⁻¹) =
      4 * objective c (graphPoint 4 g) := by
    calc
      _ = (4 * objective c (graphPoint 4 g)) *
          ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)⁻¹) := by ring
      _ = _ := by rw [hcancel, mul_one]
  rw [div_eq_mul_inv, heq] at hlt
  exact (lt_irrefl _ hlt)

#print axioms terminal_rooted_four_thirds
#print axioms OrderedShore.rooted_four_thirds
#print axioms exists_root_price

end
end CutParityLaw
