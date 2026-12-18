import CellTransport
import TripleRow
import TurnSupermodular
import TwinTriples

/-!
# Contraction preserves the subset bounds

The bounds for sets that include all or none of the new vertices follow
from the initial bounds. Supermodularity gives the bounds for all other proper sets.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V W Z : Type} [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq Z]
variable {U : V → V → V → ℝ} {T : W → W → W → ℝ}
variable {p : V → Z} {g : W → Z} {u : Z}

theorem transport_weights {k : ℕ} (hu : TripleWeights U)
    (hn : ∀ q : Z → ℕ, (∑ a, q (p a)) = (∑ b, q (g b)) + k * q u)
    (hp : ∀ f : Z → Z → Z → ℝ,
      payment T (fun a b c => f (g a) (g b) (g c)) =
        payment U (fun a b c => f (p a) (p b) (p c)) -
          2 * k * f u u u)
    (hi : ∀ a b, g a = g b → g a ≠ u → a = b)
    (h0 : ∀ v a b, 0 ≤ T v a b)
    (ha : ∀ v a b, T v a b = T v b a)
    (hc : ∀ v a b, T v a b = T a v b)
    (hd : ∀ v a, T v a a = 0)
    (ht : ∀ i j, g i = g j → ∀ a b, a ≠ i → a ≠ j → b ≠ i → b ≠ j →
      T i a b = T j a b) : TripleWeights T := by
  have htwin (S : Finset W) (i j : W) (h : g i = g j) (hi : i ∉ S) (hj : j ∉ S) :
      tripleMass T (insert i S) = tripleMass T (insert j S) := by
    rw [tripleMass_insert ha hc hd S hi, tripleMass_insert ha hc hd S hj]
    have hne {a b : W} (ha : a ∈ S) (hb : b ∉ S) : a ≠ b := fun e => hb (e ▸ ha)
    congr 2
    exact sum_congr rfl fun a ha' => sum_congr rfl fun b hb =>
      ht i j h _ _ (hne ha' hi) (hne ha' hj) (hne hb hi) (hne hb hj)
  have he : ∀ v, ∑ a, used T v a = 2 := by
    apply transport_degree hu hn hp
    intro i j h
    by_cases hij : i = j
    · rw [hij]
    have h1 := htwin ((univ.erase i).erase j) i j h (by simp) (by simp)
    rw [erase_right_comm, insert_erase (by simp [hij] : i ∈ univ.erase j),
        erase_right_comm, insert_erase (by simp [Ne.symm hij] : j ∈ univ.erase i)] at h1
    have h2 := tripleMass_erase ha hc hd univ (mem_univ i)
    have h3 := tripleMass_erase ha hc hd univ (mem_univ j)
    unfold used
    linarith
  have hpair : Paired (used T) T := by
    refine ⟨⟨h0, ha, hd, ?_, ?_⟩, fun _ _ => rfl⟩
    · intro v a
      simp
    · intro S hs
      simp [ProtectedCut] at hs
  refine ⟨h0, ha, hc, hd, he, ?_⟩
  intro S hs hne
  have hlt : S.card < Fintype.card W := by
    simpa using card_lt_card (ssubset_univ_iff.mpr hne)
  apply sub_nonpos.mp
  refine twin_supermodular (defect T) (univ.filter fun w => g w = u)
    (defect_supermodular hpair) ?_ ?_ ?_ (transport_defect hu hn hp hi) S hs hlt
  · intro A h
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h
    rw [defect, h, tripleMass_insert ha hc hd {b} (by simp [hab])]
    simp [tripleMass, hd]
  · intro A h
    have hh : Aᶜ.card = 1 := by rw [card_compl]; omega
    obtain ⟨v, hv⟩ := card_eq_one.mp hh
    rw [← compl_compl A, hv, compl_singleton, defect_erase_eq_zero ha hc hd he]
  · intro A a b ha' hb haA hbA
    have h := ((mem_filter.mp ha').2).trans (mem_filter.mp hb).2.symm
    rw [defect, defect, htwin A a b h haA hbA, card_insert_of_not_mem haA,
      card_insert_of_not_mem hbA]

#print axioms transport_weights
end
end FractionalCuts
