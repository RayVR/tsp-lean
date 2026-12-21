import EvenComponents
import OddEndpointSet

/-!
# Odd cuts and shore signs

An edge set with even degree at each vertex not in `K` has all odd vertices in `K`.
An odd cut divides the set of odd vertices.
Thus, two vertices in `K` have different signs.
-/

namespace RailBridge.Uniform
open Finset

theorem odd_shore {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : E → V × V) (K W : Finset V) (F : Finset E)
    (hd : ∀ e ∈ F, (g e).1 ∈ W ∧ (g e).2 ∈ W)
    (he : ∀ v ∈ W, v ∉ K → (F ∩ border g {v}).card = 2)
    (f : V → Bool)
    (ho : Odd (univ.filter fun e : ↥F => f (g e).1 ≠ f (g e).2).card) :
    ∃ i ∈ K, ∃ j ∈ K, f i ≠ f j := by
  obtain ⟨S, hSe, _, hScut⟩ := FractionalCuts.odd_endpoint_set (fun e : ↥F => g e)
  have hSK : S ⊆ K := by
    intro v hvS
    have hodd : Odd (univ.filter fun e : ↥F =>
        decide ((g e).1 ∈ ({v} : Finset V)) ≠ decide ((g e).2 ∈ ({v} : Finset V))).card :=
      (hScut {v}).mp (by simp [hvS])
    have hcard : (univ.filter fun e : ↥F =>
        decide ((g e).1 ∈ ({v} : Finset V)) ≠ decide ((g e).2 ∈ ({v} : Finset V))).card =
        (F ∩ border g {v}).card := by
      refine card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro e hmem
        simp only [mem_filter, mem_univ, true_and, ne_eq, decide_eq_decide] at hmem
        exact mem_inter.mpr ⟨e.2, mem_border.mpr hmem⟩
      · intro e hmem
        obtain ⟨heF, heb⟩ := mem_inter.mp hmem
        exact ⟨⟨e, heF⟩, by simpa [ne_eq, decide_eq_decide] using mem_border.mp heb, rfl⟩
    rw [hcard] at hodd
    have hvW : v ∈ W := by
      obtain ⟨e, hemem⟩ := card_pos.mp hodd.pos
      obtain ⟨heF, heb⟩ := mem_inter.mp hemem
      have hne : ¬ ((g e).1 = v ↔ (g e).2 = v) := by simpa using mem_border.mp heb
      rcases hd e heF with ⟨h1, h2⟩
      by_cases h1v : (g e).1 = v
      · exact h1v ▸ h1
      · have h2v : (g e).2 = v := by tauto
        exact h2v ▸ h2
    by_cases hvK : v ∈ K
    · exact hvK
    · rw [he v hvW hvK] at hodd
      exact absurd hodd (Nat.not_odd_iff_even.mpr even_two)
  let U : Finset V := univ.filter fun v => f v = true
  have hUS : Odd (U ∩ S).card := by
    refine (hScut U).mpr ?_
    convert ho using 2
    ext e
    simp [U]
  obtain ⟨i, hi⟩ := card_pos.mp hUS.pos
  obtain ⟨hiU, hiS⟩ := mem_inter.mp hi
  have hne : U ∩ S ≠ S := by
    intro heq
    rw [heq] at hUS
    exact Nat.not_odd_iff_even.mpr hSe hUS
  have hss : U ∩ S ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, hne⟩
  obtain ⟨j, hjS, hjUS⟩ := exists_of_ssubset hss
  have hjU : j ∉ U := fun h => hjUS (mem_inter.mpr ⟨h, hjS⟩)
  refine ⟨i, hSK hiS, j, hSK hjS, ?_⟩
  simp only [U, mem_filter, mem_univ, true_and] at hiU hjU
  intro heq
  exact hjU (heq ▸ hiU)

#print axioms odd_shore

end RailBridge.Uniform
