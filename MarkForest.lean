import MarkLinks

/-!
# A forest of agreements in every optimal row

Contract a set of interior edges with a small total price after
credits. The links with equal colors form a forest in each such row.
Each link occurs with probability one third. Thus every subset of
links has size at most three times its rank after contraction.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u : V} {w : E → ℝ} {C : V → (E → Bool) → ℝ}
    {r : Fin 4 → E} {s : Fin 4} {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}
    {ρ : ℝ} {n : ℕ} {F : Finset E} {D : Finset V}

variable (ih : AtomicPrices n) (h4 : 4 ≤ Fintype.card V) (hn : Fintype.card V ≤ n + 1)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (h : BalancedTest g u r s w (fun y => ∑ t, C t y) ρ p x H)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hC : ∀ t, StarPrice (star g t) (C t)) (h0 : C u = fun _ => 0)
    (P : PairCharges g u C) {m : V → Fin 3} (hm : ∀ t j, j ≠ m t → P.a t j ≤ 0)
    (hf : ∀ e ∈ F, e ∉ star g u) (hd : ∀ v ∈ D, 0 < P.a v (m v))
include ih h4 hn hg hl h6 h hr hi hC h0 P hm hf hd

/-- An agreement link cannot have a second path with a small cost
after credit for a single edge and for all current repairs. -/
theorem BalancedTest.mark_forest {i : I} (hp : 0 < p i) {a : E}
    (hw : 3 * (∑ e ∈ F, w e) + 2 * (∑ e ∈ F.erase a, w e) + 2 * (∑ e ∈ F \ H i, w e) <
      2 * (6 * ρ - 1))
    (he : ∀ v ∈ D, x i (P.d v 0) = x i (P.d v (m v).succ)) :
    ∀ e ∈ D.image (Sum.inr : V → E ⊕ V),
      ¬ Spans (P.links m) (F.image Sum.inl ∪ (D.image Sum.inr).erase e) {e} := by
  intro e hmem hs
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hmem
  obtain ⟨B,hB,hb⟩ := hs.even_through (by simp)
  let A := insert (Sum.inr v : E ⊕ V) B
  let Y (d) := decide (Sum.inl d ∈ A)
  obtain ⟨hy,ht⟩ := P.project_links m hb
  have hY (d) (h : Y d = true) : d ∈ F := by
    have ha : Sum.inl d ∈ B := by simpa [Y,A] using h
    simpa using hB ha
  have ho (d) (hd : d ∈ star g u) : Y d = false :=
    Bool.eq_false_iff.mpr fun h => hf d (hY _ h) hd
  have hsub : color Y true ⊆ F := fun d hd => hY d (mem_filter.mp hd).2
  have hv' : Y (P.d v 0) ≠ Y (P.d v (m v).succ) := (ht v (hd v hv)).mpr (mem_insert_self _ _)
  obtain ⟨t,j,hj,hs',hne⟩ :=
    h.different_mark hg hl hi P hy ho ih h4 hn h6 hr hC h0 (fun t => ⟨m t,hm t⟩)
      (hd v hv) hv' hsub hp hw
  have hjm : j = m t := by_contra fun hn => not_lt.mpr (hm t _ hn) hj
  subst j
  apply hne
  apply he t
  rcases mem_insert.mp ((ht _ hj).mp hs') with htv|hbt
  · exact (Sum.inr.inj htv).symm ▸ hv
  have hbt' := hB hbt
  simpa using (mem_erase.mp ((mem_union.mp hbt').resolve_left (by simp))).2

/-- For each set of positive links, its size is at most three times
the decrease of the component count when all its links enter. -/
theorem BalancedTest.mark_density
    (hw : ∀ i, 0 < p i → ∃ a : E,
      3 * (∑ e ∈ F, w e) + 2 * (∑ e ∈ F.erase a, w e) + 2 * (∑ e ∈ F \ H i, w e) <
        2 * (6 * ρ - 1))
    (heq : ∀ t (j : Fin 3), P.a t j ≠ 0 → sep p x (P.d t 0) (P.d t j.succ) = 2/3) :
    D.card + 3 * (clusters (P.links m) (F.image Sum.inl ∪ D.image Sum.inr) univ).parts.card ≤
      3 * (clusters (P.links m) (F.image Sum.inl) univ).parts.card := by
  let R := (clusters (P.links m) (F.image Sum.inl) univ).parts.card
  let T := (clusters (P.links m) (F.image Sum.inl ∪ D.image Sum.inr) univ).parts.card
  let A (i) := D.filter (fun v => x i (P.d v 0) = x i (P.d v (m v).succ))
  have hrow (i) (hi' : 0 < p i) : (A i).card + T ≤ R := by
    have has : A i ⊆ D := filter_subset _ _
    obtain ⟨a,ha⟩ := hw i hi'
    have hb := h.mark_forest ih h4 hn hg hl h6 hr hi hC h0 P hm hf
      (fun v (hv : v ∈ A i) => hd _ (has hv)) hi' ha (fun _ h => (mem_filter.mp h).2)
    have hc := bridge_count hb
    rw [card_image_of_injective _ Sum.inr_injective] at hc
    exact (Nat.add_le_add_left (clusters_mono
      (union_subset_union (Subset.refl _) (image_mono _ has))) _).trans hc
  have hsum : (∑ i, p i * ((A i).card : ℝ)) = D.card * (1/3:ℝ) := by
    have hid (i) : ((A i).card : ℝ) =
        ∑ v ∈ D, (1 - diff (x i (P.d v 0)) (x i (P.d v (m v).succ))) := by
      rw [show (A i).card = _ from card_filter _ _]
      push_cast
      refine sum_congr rfl fun v _ => ?_
      unfold diff
      split <;> norm_num
    simp only [hid,mul_sum]
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun v hv => ?_
    simp only [mul_sub,mul_one,sum_sub_distrib,h.mass.2]
    have hsep := heq v (m v) (hd v hv).ne'
    unfold sep rate at hsep
    linarith only [hsep]
  have hmean : (∑ i, p i * (((A i).card : ℝ) + T)) ≤ ∑ i, p i * R := by
    refine sum_le_sum fun i _ => ?_
    rcases (h.mass.1 i).eq_or_lt with hi'|hi'
    · simp [← hi']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hrow i hi') hi'.le
  simp only [mul_add,sum_add_distrib,hsum,← sum_mul,h.mass.2,one_mul] at hmean
  exact_mod_cast (by linarith only [hmean] : (D.card : ℝ) + 3 * T ≤ 3 * R)

#print axioms BalancedTest.mark_forest
#print axioms BalancedTest.mark_density

end
end RailBridge.Paired
