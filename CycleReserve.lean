import CycleBalance
import MissedBudget
import CycleCutBudget
import SaturatedForest

/-!
# Forests from a distribution of cycles

Each sample gives a connected graph on a subset of vertices, or the empty set.
The edge budget for completion is the target minus half the mean use in the sample.
A cut that each sample crosses at most two times needs only the initial cut bound.
-/

namespace RailBridge

open Finset

variable {R V E : Type} [Fintype R] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E]

/-- The remaining capacities are the exact mean incidences of forests.
The forests complete the selected subgraphs to connected spanning graphs. -/
theorem cycle_reserve (g : E → V × V)
    (U : R → Finset V) (T : R → Finset E) (p : R → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (hT : ∀ s, ∀ i ∈ T s, (g i).1 ∈ U s ∧ (g i).2 ∈ U s)
    (hcard : ∀ s, (T s).card = (U s).card)
    (hcluster : ∀ s, ∀ f : V → V, (∀ e ∈ T s, f (g e).1 = f (g e).2) →
      ∀ i ∈ U s, ∀ j ∈ U s, f i = f j)
    (hγ : ∀ i, (∑ s, if i ∈ U s then p s else 0) ≤ 2/3)
    (hbalance : (∑ s, p s * ((U s).card : ℝ)) +
      2 * (∑ s, if U s = ∅ then p s else 0) = (2/3) * Fintype.card V)
    (a b : E → ℝ) (ha : ∑ i, a i = (Fintype.card V : ℝ) / 2)
    (hb : ∀ i, b i = (4/3) * a i - (∑ s, if i ∈ T s then p s else 0) / 2)
    (hn : ∀ i, 0 ≤ b i)
    (hcut : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      1 ≤ ∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else a i)
    (hc : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      (2 ≤ A.card ∧ 2/3 ≤ ∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else b i) ∨
      ∀ s, ((T s).filter fun i => ¬ ((g i).1 ∈ A ↔ (g i).2 ∈ A)).card ≤ 2) :
    ∃ (J : Type) (_ : Fintype J) (z : J → ℝ) (S : J → R → Finset E),
      (∀ j, 0 ≤ z j) ∧ (∑ j, z j = 1) ∧
      (∀ j s, Connected g (S j s ∪ T s)) ∧
      (∀ j s, ∀ A ⊆ S j s, A.Nonempty → ∃ u : V → Bool,
        (∀ e ∈ T s, u (g e).1 = u (g e).2) ∧
        Odd (A.filter fun e => u (g e).1 ≠ u (g e).2).card) ∧
      ∀ e, (∑ j, z j * Use p (S j) e) = b e := by
  let d := fun v => (1:ℝ)/3 - (∑ s, if v ∈ U s then p s else 0) / 2
  have hd : ∀ i, 0 ≤ d i := fun i => by dsimp [d]; linarith [hγ i]
  obtain ⟨htot, f, hf, hsize⟩ :=
    cycle_balance U T p hp1 a b d hcard ha hb (fun _ => rfl) hbalance
  have hpart := partition_of_misses g U p b hn d htot.le
    (fun A he ho => missed_cut_bound g U T p hp hp1 d hd (fun _ => rfl)
      hT a b hb A he (hcut A he ho) (hc A he ho)) T hp hcluster
  have hg : Connected g univ := by
    intro y hy i j
    by_contra hij
    let A := univ.filter fun v => y v = y i
    have hne : A.Nonempty := ⟨i, by simp [A]⟩
    have hco : Aᶜ.Nonempty := ⟨j, by simp [A,Ne.symm hij]⟩
    have h := hcut A hne hco
    have he : ∀ e, (g e).1 ∈ A ↔ (g e).2 ∈ A := by
      intro e
      simp [A, hy e (mem_univ e)]
    norm_num [he] at h
  exact saturated_forest g hg T p hp b hpart f
    (fun s i hi => hf s _ (hT s i hi).1 _ (hT s i hi).2) hsize.le

#print axioms cycle_reserve

end RailBridge
