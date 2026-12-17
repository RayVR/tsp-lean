import RankOneBackward

/-!
# Singleton leaves for a split

Singleton copies keep the family laminar.
They change pair lengths only at the selected endpoints.
-/

namespace HalfCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Add `k` singleton copies for each vertex in `S`. -/
def singletonCopies (k : ℕ) (S : Finset V) : Multiset (Finset V) :=
  S.1.bind fun v => Multiset.replicate k ({v} : Finset V)

/-- The family stays laminar with the same root. Each pair has a specified length. -/
theorem singleton_shift (r : V) (S : Finset V)
    [DecidablePred (large (V := V))]
    (hr : r ∉ S) (K : Multiset (Finset V))
    (hK : ∀ T ∈ K, T.Nonempty ∧ r ∉ T)
    (hlam : ∀ A ∈ K, ∀ B ∈ K, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (k : ℕ) :
    let P := singletonCopies k S
    (∀ T ∈ K + P, T.Nonempty ∧ r ∉ T) ∧
      (∀ A ∈ K + P, ∀ B ∈ K + P, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧
      (K + P).filter large = K.filter large ∧
      P.card = k * S.card ∧
      ∀ a b, a ≠ b → lengthSum P a b =
        (if a ∈ S then k else 0) + if b ∈ S then k else 0 := by
  classical
  dsimp only
  have hmem {T : Finset V} (hT : T ∈ singletonCopies k S) :
      ∃ v ∈ S, T = {v} := by
    obtain ⟨v, hv, hrep⟩ := Multiset.mem_bind.mp hT
    obtain ⟨_, hTv⟩ := Multiset.mem_replicate.mp hrep
    exact ⟨v, hv, hTv⟩
  have hroot : ∀ T ∈ K + singletonCopies k S, T.Nonempty ∧ r ∉ T := by
    intro T hT
    rcases Multiset.mem_add.mp hT with hTK | hTP
    · exact hK T hTK
    · obtain ⟨v, hv, rfl⟩ := hmem hTP
      refine ⟨singleton_nonempty v, ?_⟩
      intro hrv
      apply hr
      have heq : r = v := mem_singleton.mp hrv
      exact heq ▸ hv
  have hmix (T : Finset V) (v : V) :
      Disjoint T {v} ∨ T ⊆ {v} ∨ {v} ⊆ T := by
    by_cases hv : v ∈ T
    · exact Or.inr (Or.inr (by simpa using hv))
    · exact Or.inl (Finset.disjoint_singleton_right.mpr hv)
  have hlam' : ∀ A ∈ K + singletonCopies k S, ∀ B ∈ K + singletonCopies k S,
      Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
    intro A hA B hB
    rcases Multiset.mem_add.mp hA with hAK | hAP
    · rcases Multiset.mem_add.mp hB with hBK | hBP
      · exact hlam A hAK B hBK
      · obtain ⟨v, hv, rfl⟩ := hmem hBP
        exact hmix A v
    · obtain ⟨v, hv, rfl⟩ := hmem hAP
      rcases Multiset.mem_add.mp hB with hBK | hBP
      · rcases hmix B v with hd | hBv | hvB
        · exact Or.inl hd.symm
        · exact Or.inr (Or.inr hBv)
        · exact Or.inr (Or.inl hvB)
      · obtain ⟨w, hw, rfl⟩ := hmem hBP
        by_cases hvw : v = w
        · subst w
          exact Or.inr (Or.inl (subset_refl _))
        · exact Or.inl (disjoint_singleton.mpr hvw)
  have hfilter : (K + singletonCopies k S).filter large = K.filter large := by
    rw [Multiset.filter_add]
    have hz : (singletonCopies k S).filter large = 0 := by
      rw [Multiset.filter_eq_nil]
      intro T hT hlarge
      obtain ⟨v, hv, rfl⟩ := hmem hT
      simp [large] at hlarge
    rw [hz, add_zero]
  have hcard : (singletonCopies k S).card = k * S.card := by
    simp [singletonCopies, Multiset.card_bind, Function.comp_def]
    ring
  have hlength (a b : V) (hab : a ≠ b) :
      lengthSum (singletonCopies k S) a b =
        (if a ∈ S then k else 0) + if b ∈ S then k else 0 := by
    have h (v : V) : k * across ({v} : Finset V) a b =
        (if a = v then k else 0) + if b = v then k else 0 := by
      by_cases ha : a = v <;> by_cases hb : b = v <;> simp [across, ha, hb] at *
    simp only [singletonCopies, lengthSum, Multiset.map_bind, Multiset.sum_bind,
      Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
    change (∑ v ∈ S, k * across ({v} : Finset V) a b) = _
    simp [h, sum_add_distrib]
  exact ⟨hroot, hlam', hfilter, hcard, hlength⟩

#print axioms singleton_shift

end

end HalfCuts
