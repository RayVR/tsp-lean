import AugmentedMatching
import FiveGraph

/-!
# Pinned matching law on pentagon sites

A simple 5-regular site graph with a perfect matching `A` gives a weighted
matching law. Each nonconstant cut has a minimum of 3 edges, and each 3-edge
cut has only edges in `A`. Each edge in `A` occurs in `1 / 3` of the
matchings, and each other edge occurs in `1 / 6`. Two adjacent ports at
a site have a total weight from `1 / 3` to `1 / 2`.
-/

namespace CircuitSwitch

open Finset RailBridge

theorem pinned_law {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    (p : (E × Bool) ≃ (I × Fin 5)) (hs : Simple (fun z => (p z).1))
    (A : Finset E) (hA : Perfect (fun z => (p z).1) A)
    (hcut : ∀ f : I → Bool, PathSubtour.Nonconstant f →
      3 ≤ boundary (fun e => ((p (e,false)).1,(p (e,true)).1)) f)
    (hthree : ∀ f : I → Bool, boundary (fun e => ((p (e,false)).1,(p (e,true)).1)) f = 3 →
      ∀ e, f (p (e,false)).1 ≠ f (p (e,true)).1 → e ∈ A) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (M : J → Finset E),
      (∀ j i, ∃! k : Fin 5, (p.symm (i,k)).1 ∈ M j) ∧
      (∀ e, ((univ.filter fun j => e ∈ M j).card : ℝ) =
        Fintype.card J * (if e ∈ A then 1/3 else 1/6)) ∧
      ∀ i k, let v := fun l => if (p.symm (i,l)).1 ∈ A then (1/3 : ℝ) else 1/6
        1/3 ≤ v k + v (k+1) ∧ v k + v (k+1) ≤ 1/2 := by
  let d : E → I × I := fun e => ((p (e, false)).1, (p (e, true)).1)
  have hAsum : ∀ F : I → ℕ, (∑ e ∈ A, (F (d e).1 + F (d e).2)) = ∑ i, F i := by
    intro F
    have hprod : (∑ e ∈ A, (F (d e).1 + F (d e).2)) =
        ∑ z ∈ A ×ˢ (univ : Finset Bool), F (p z).1 := by
      rw [sum_product]
      refine sum_congr rfl fun e _ => ?_
      simp [d, Fintype.sum_bool, add_comm]
    rw [hprod, ← Finset.sum_fiberwise (A ×ˢ (univ : Finset Bool)) (fun z => (p z).1)
      (fun z => F (p z).1)]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨z₀, ⟨hz₀, hA₀⟩, huniq⟩ := hA i
    have hfilt : (A ×ˢ (univ : Finset Bool)).filter (fun z => (p z).1 = i) = {z₀} := by
      ext z
      simp only [mem_filter, mem_product, mem_univ, and_true, mem_singleton]
      exact ⟨fun ⟨hA', hp'⟩ => huniq z ⟨hp', hA'⟩, fun hz => hz ▸ ⟨hA₀, hz₀⟩⟩
    rw [hfilt, sum_singleton]
    exact congrArg F hz₀
  obtain ⟨J, _, _, M, hcov, hfreq⟩ :=
    CyclePorts.augmented_matching d hs.no_loop (CyclePorts.port_regular p) A hAsum hcut hthree
  refine ⟨J, inferInstance, inferInstance, M,
    fun j i => CyclePorts.port_match p hs.no_loop (M j) i (hcov j i), ?_, ?_⟩
  · intro e
    have hf := hfreq e
    by_cases he : e ∈ A <;> simp only [he, ↓reduceIte] at hf ⊢
    · have hr : (6 : ℝ) * ((univ.filter fun j => e ∈ M j).card : ℝ) = 2 * Fintype.card J := by
        exact_mod_cast hf
      linarith
    · have hr : (6 : ℝ) * ((univ.filter fun j => e ∈ M j).card : ℝ) = 1 * Fintype.card J := by
        exact_mod_cast hf
      linarith
  · intro i k
    dsimp only
    have hnot : ¬ ((p.symm (i, k)).1 ∈ A ∧ (p.symm (i, k + 1)).1 ∈ A) := by
      rintro ⟨h1, h2⟩
      obtain ⟨_, _, huniq⟩ := hA i
      have heq : p.symm (i, k) = p.symm (i, k + 1) :=
        (huniq _ ⟨by simp, h1⟩).trans (huniq _ ⟨by simp, h2⟩).symm
      have hk : k = k + 1 := congrArg Prod.snd (p.symm.injective heq)
      exact (show ∀ t : Fin 5, t ≠ t + 1 by decide) k hk
    by_cases h1 : (p.symm (i, k)).1 ∈ A <;> by_cases h2 : (p.symm (i, k + 1)).1 ∈ A
    · exact (hnot ⟨h1, h2⟩).elim
    all_goals simp only [h1, h2, ↓reduceIte]; norm_num

#print axioms pinned_law

end CircuitSwitch
