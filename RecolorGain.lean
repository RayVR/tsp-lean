import RecolorPrice
import PaidPath

/-!
# Credit for the connections that a color change creates

Make a set Y free in both colors of the original row.
The old repair outside Y suffices. Any reduction of its cost
also reduces the price bound for a change of color on Y.
The proof uses supermodularity once for each color.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {W E : Type} [Fintype E] [DecidableEq E] {G : E → W × W}
    {w : E → ℝ} {x y : E → Bool} {H Y : Finset E}

private theorem opposite_sum (H : Finset E) (x : E → Bool) (w : E → ℝ) :
    (∑ b, ∑ e ∈ H \ color x b, w e) = ∑ e ∈ H, w e := by
  have hu : (H \ color x true) ∪ (H \ color x false) = H := by
    ext e
    cases he : x e <;> simp [color,he]
  have hd : Disjoint (H \ color x true) (H \ color x false) := by
    apply disjoint_left.mpr
    intro e
    cases he : x e <;> simp [color,he]
  rw [Fintype.sum_bool,← sum_union hd,hu]

/-- All credits are nonnegative, even for a repair of arbitrary cost. -/
theorem free_repair_le (hall : Connected G univ) (h : ∀ b, Connected G (color x b ∪ H))
    (Y : Finset E) (w : E → ℝ) :
    (∑ b, fee G w (color x b ∪ Y)) ≤ ∑ e ∈ H \ Y, w e := by
  rw [← opposite_sum (H \ Y) x]
  refine sum_le_sum fun b _ => fee_le hall (connected_mono (h b) ?_)
  intro e he
  simp only [mem_union,mem_sdiff] at he ⊢
  tauto

private theorem fee_recolor (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    (hy : ∀ e, e ∈ Y ↔ x e ≠ y e) (H : Finset E) (b : Bool) :
    fee G w (color y b) + fee G w (color x b ∪ (H ∩ Y)) ≤
      ((∑ e ∈ H \ color y b, w e) + fee G w (H ∪ (color x b \ Y))) +
        fee G w (color x b ∪ Y) := by
  let A := color x b \ Y ∪ (H ∩ color y b)
  have ha : A ⊆ color x b ∪ (H ∩ Y) := by
    intro e he
    cases b <;> cases hx : x e <;> cases hy' : y e <;>
      simp [A,color,hy,hx,hy'] at he ⊢ <;> tauto
  have hy' : A ∪ color y b = color y b := by
    ext e
    cases b <;> cases hx : x e <;> cases h' : y e <;>
      simp [A,color,hy,hx,h']
  have hu : color x b ∪ (H ∩ Y) ∪ color y b = color x b ∪ Y := by
    ext e
    cases b <;> cases hx : x e <;> cases h' : y e <;>
      simp [color,hy,hx,h']
  have hh : A ∪ (H \ color y b) = H ∪ (color x b \ Y) := by
    ext e
    simp only [A,mem_union,mem_inter,mem_sdiff]
    tauto
  have hs := fee_union (w := w) hall _ _ (color y b) ha
  rw [hy',hu] at hs
  have hb := fee_purchase hall hw A (H \ color y b)
  rw [hh] at hb
  exact hs.trans (add_le_add hb le_rfl)

/-- Losses and savings for the same change. The first two terms on
the left after the new repair cost give the full saving when Y is free. -/
theorem repair_gain (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    (hm : ∀ D, (∀ b, Connected G (color x b ∪ D)) →
      (∑ e ∈ H, w e) ≤ ∑ e ∈ D, w e)
    (hy : ∀ e, e ∈ Y ↔ x e ≠ y e) :
    ∃ F : Finset E, (∀ b, Connected G (color y b ∪ F)) ∧
      (∑ e ∈ F, w e) + ((∑ e ∈ H \ Y, w e) - ∑ b, fee G w (color x b ∪ Y)) ≤
        (∑ e ∈ H, w e) + ∑ b, fee G w (H ∪ (color x b \ Y)) := by
  obtain ⟨F,hF,hc⟩ := repair_over hall hw ∅ y
  simp only [sum_empty,empty_union,zero_add] at hc
  obtain ⟨D,hD,hd⟩ := repair_over hall hw (H ∩ Y) x
  have hd' := (hm D hD).trans hd
  simp only [union_comm (H ∩ Y)] at hd'
  have hs := sum_le_sum (s := univ) fun b _ => fee_recolor hall hw hy H b
  simp only [sum_add_distrib,opposite_sum] at hs
  have ht := sum_sdiff (f := w) (inter_subset_left (s₁ := H) (s₂ := Y))
  rw [sdiff_inter_self_left] at ht
  exact ⟨F,hF,by linarith only [hc,hd',hs,ht]⟩

/-- A changed edge crosses a monochrome cut. If no changed repair
crosses it, the credit includes one repair across the cut. -/
theorem free_repair_cut [Fintype W] [DecidableEq W] (hall : Connected G univ)
    (h : ∀ b, Connected G (color x b ∪ H)) {d : E} (hd : d ∈ Y)
    (f : W → Bool) (hf : f (G d).1 ≠ f (G d).2)
    (hx : ∀ e, f (G e).1 ≠ f (G e).2 → x e = x d)
    (hn : ∀ e ∈ H ∩ Y, f (G e).1 = f (G e).2) (w : E → ℝ) :
    ∃ a ∈ H \ Y, f (G a).1 ≠ f (G a).2 ∧
      (∀ b, Connected G (color x b ∪ (H.erase a ∪ Y))) ∧
      w a ≤ (∑ e ∈ H \ Y, w e) - ∑ b, fee G w (color x b ∪ Y) := by
  let b := !(x d)
  have hn' (e) (he : f (G e).1 ≠ f (G e).2) : e ∉ color x b := by
    simp [color,b,hx e he]
  have hd' : d ∉ color x b ∪ H := fun h' => hf (hn d
    (mem_inter.mpr ⟨(mem_union.mp h').resolve_left (hn' d hf),hd⟩))
  have hs : Spans G (color x b ∪ H) {d} := fun z hz _ _ => h b z hz _ _
  obtain ⟨A,hA,ha⟩ := hs.even_through hd'
  obtain ⟨a,hmem,hne⟩ : ∃ a ∈ A, f (G a).1 ≠ f (G a).2 := by
    by_contra! he
    apply hf
    apply even_spans ha d f _ d (mem_insert_self _ _)
    intro e he'
    exact he e ((mem_insert.mp (mem_erase.mp he').2).resolve_left (mem_erase.mp he').1)
  have haH := (mem_union.mp (hA hmem)).resolve_left (hn' a hne)
  have haY : a ∈ H \ Y := mem_sdiff.mpr ⟨haH,fun h' => hne (hn _ (mem_inter.mpr ⟨haH,h'⟩))⟩
  have hc (c) : Connected G (color x c ∪ (H.erase a ∪ Y)) := by
    intro z hz
    apply h c z
    intro e he
    rcases mem_union.mp he with he | he
    · exact hz _ (mem_union_left _ he)
    by_cases he' : e = a
    · subst e
      by_cases hcb : c = b
      · subst c
        apply even_spans ha a z _ a (mem_insert_of_mem hmem)
        intro j hj
        obtain ⟨hne',hj⟩ := mem_erase.mp hj
        rcases mem_insert.mp hj with rfl | hj
        · exact hz _ (mem_union_right _ (mem_union_right _ hd))
        rcases mem_union.mp (hA hj) with hj|hj
        · exact hz _ (mem_union_left _ hj)
        exact hz _ (mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨hne',hj⟩)))
      have hec : x a = c := (hx _ hne).trans
        ((show ∀ a b : Bool, b ≠ (!a) → a = b by decide) _ _ hcb)
      exact hz _ (mem_union_left _ (by simp [color,hec]))
    exact hz _ (mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨he',he⟩)))
  have hcost := free_repair_le hall hc Y w
  have hu : (H.erase a ∪ Y) \ Y = (H \ Y).erase a := by
    ext e
    simp only [mem_sdiff,mem_union,mem_erase]
    tauto
  rw [hu] at hcost
  exact ⟨a,haY,hne,hc,by linarith only [hcost,sum_erase_add (H \ Y) w haY]⟩

#print axioms free_repair_cut
#print axioms free_repair_le
#print axioms repair_gain

end
end RailBridge.Paired
