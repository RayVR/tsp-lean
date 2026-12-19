import TightMerges
import CutObjectives
import Mathlib.Data.Sym.Sym2

/-!
# Detecting a simple quotient from the costs of cuts

Give the same label to all cities in one part.
A simple 4-regular quotient with half-weight edges has no tight union of two parts.
-/

namespace FractionalCuts

open Finset CutObjectives

noncomputable section

variable {V I E : Type} [Fintype V] [Fintype I] [Fintype E]
  [DecidableEq V] [DecidableEq I] {x : V → V → ℝ}

theorem not_cycleCuts_of_simple_quotient (hx : SubtourFeasible x)
    (f : V → I) (hf : Function.Surjective f) (hi : 3 ≤ Fintype.card I)
    (a b : E → I) (hne : ∀ e, a e ≠ b e)
    (hs : Function.Injective fun e => s(a e, b e))
    (hd : ∀ g : I → ℝ, (∑ e, (g (a e) + g (b e))) = 4 * ∑ i, g i)
    (hc : ∀ c : I → I → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      2 * objective (fun u v => c (f u) (f v)) x = ∑ e, c (a e) (b e)) :
    ¬ HasStrictCycleCuts x := by
  let U (i : I) := univ.filter fun v => f v = i
  have hm (i : I) (v : V) : v ∈ U i ↔ f v = i := by simp [U]
  have hn (i : I) : (U i).Nonempty := by
    obtain ⟨v, hv⟩ := hf i
    exact ⟨v, (hm i v).mpr hv⟩
  have inj : Function.Injective U := by
    intro i j h
    obtain ⟨v, hv⟩ := hn i
    exact ((hm i v).mp hv).symm.trans ((hm j v).mp (h ▸ hv))
  let P : Finpartition (univ : Finset V) :=
    Finpartition.ofExistsUnique (univ.image U) (fun _ _ => subset_univ _)
      (by
        intro v _
        refine ⟨U (f v), ⟨mem_image_of_mem U (mem_univ _), (hm _ _).mpr rfl⟩, ?_⟩
        rintro _ ⟨hA, hv⟩
        obtain ⟨i, _, rfl⟩ := mem_image.mp hA
        exact congrArg U ((hm i v).mp hv).symm)
      (by
        intro h
        obtain ⟨i, _, he⟩ := mem_image.mp h
        exact (hn i).ne_empty he)
  have hP : P.parts = univ.image U := rfl
  have cut (S : Finset V) (T : Finset I) (hT : ∀ v, v ∈ S ↔ f v ∈ T) :
      2 * cutWeight x S = ∑ e, delta T (a e) (b e) := by
    have hδ : delta S = fun u v => delta T (f u) (f v) := by
      funext u v
      simp only [delta, hT]
    rw [← objective_delta hx.symm S, hδ]
    exact hc _ (delta_symm T) (by simp [delta])
  have single (i : I) : IsTightCut x (U i) := by
    refine ⟨hn i, ?_, ?_⟩
    · intro he
      haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨j, hj⟩ := exists_ne i
      obtain ⟨v, hv⟩ := hf j
      exact hj (hv.symm.trans ((hm i v).mp (he.symm ▸ mem_univ v)))
    · have h := cut (U i) {i} (by simp [hm])
      let g (j : I) : ℝ := if j = i then 1 else 0
      have hh (e : E) : delta {i} (a e) (b e) = g (a e) + g (b e) := by
        have he := hne e
        by_cases ha : a e = i
        · have hb : b e ≠ i := fun h => he (ha.trans h.symm)
          simp [delta, g, ha, hb]
        by_cases hb : b e = i <;> simp [delta, g, ha, hb]
      simp_rw [hh] at h
      rw [hd] at h
      simp [g] at h
      linarith
  have ht (A) (h : A ∈ P.parts) : IsTightCut x A := by
    rw [hP] at h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact single i
  refine not_strictCycleCuts_of_no_tight_pair hx P ht ?_ ?_
  · simpa only [hP, card_image_of_injective _ inj, card_univ] using hi
  intro A hA B hB hAB h
  rw [hP] at hA hB
  obtain ⟨i, _, rfl⟩ := mem_image.mp hA
  obtain ⟨j, _, rfl⟩ := mem_image.mp hB
  have hij : i ≠ j := fun he => hAB (congrArg U he)
  have h1 := cut (U i) {i} (by simp [hm])
  have h2 := cut (U j) {j} (by simp [hm])
  have h3 := cut (U i ∪ U j) {i, j} (by simp [hm])
  rw [(single i).2.2] at h1
  rw [(single j).2.2] at h2
  rw [h.2.2] at h3
  have term (u v : I) :
      delta {i} u v + delta {j} u v =
        delta {i, j} u v + 2 * (if s(u, v) = s(i, j) then (1 : ℝ) else 0) := by
    have casesOf (a : I) : a = i ∨ a = j ∨ (a ≠ i ∧ a ≠ j) := by tauto
    rcases casesOf u with hu | hu | hu <;> rcases casesOf v with hv | hv | hv <;>
      norm_num [delta, Sym2.eq_iff, hu, hv, hij, Ne.symm hij]
  have h4 := sum_congr (s₁ := (univ : Finset E)) rfl (fun e _ => term (a e) (b e))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_boole, ← h1, ← h2, ← h3] at h4
  have hone : (univ.filter fun e => s(a e, b e) = s(i, j)).card ≤ 1 := by
    rw [card_le_one]
    intro e he d hd'
    exact hs ((mem_filter.mp he).2.trans (mem_filter.mp hd').2.symm)
  have hreal : ((univ.filter fun e => s(a e, b e) = s(i, j)).card : ℝ) ≤ 1 := by
    exact_mod_cast hone
  linarith

end

end FractionalCuts
