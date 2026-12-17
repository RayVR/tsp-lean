import TerminalPartition

/-!
# Decomposition of even laminar distances

Each partition adds two times its unit distance.
The sum of the numbers of parts equals the number of cuts.
All the partitions are compatible in pairs.
-/

namespace HalfCuts
open Finset Domino
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Each even laminar distance is the sum of compatible partition distances,
with a factor of two. -/
theorem partition_system (F : Finset (Finset V)) (r : V)
    (hn : ∀ S ∈ F, S.Nonempty ∧ r ∉ S)
    (hl : ∀ S ∈ F, ∀ T ∈ F, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (he : ∀ a b, Even (span F a b)) :
    ∃ s : Finset (Finpartition (univ : Finset V)),
      (∀ P ∈ s, 3 ≤ P.parts.card) ∧
      (∀ P ∈ s, ∀ Q ∈ s, P ≠ Q → Compatible P Q) ∧
      cells s = F.card ∧ ∀ a b, span F a b = 2 * changes s a b := by
  classical
  induction F using Finset.strongInductionOn
  · rename_i F ih
    by_cases hf : F.Nonempty
    · obtain ⟨P,G,D,hg,hp,hc,hs,hz⟩ := peel_partition F r hf hn hl he
      have he' (a b) : Even (span G a b) := by
        have hh := he a b
        rw [hs,Nat.even_iff] at hh
        rw [Nat.even_iff]
        omega
      obtain ⟨s,hn',hl',hc',hs'⟩ := ih G hg (fun A hA => hn _ (hg.1 hA))
        (fun A hA B hB => hl _ (hg.1 hA) _ (hg.1 hB)) he'
      haveI : Nontrivial ↥P.parts :=
        Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
      obtain ⟨E,hE⟩ := exists_ne D
      obtain ⟨u,hu⟩ := label_surjective P E
      have hlink (Q) (hQ : Q ∈ s) : Compatible P Q := by
        refine ⟨D,label Q u,fun v => or_iff_not_imp_left.mpr fun hv => ?_⟩
        have h0 := hz v u hv (hu ▸ hE)
        rw [hs'] at h0
        have ht : step (label Q) v u ≤ changes s v u :=
          single_le_sum (f := fun R => step (label R) v u) (fun _ _ => Nat.zero_le _) hQ
        by_contra hne
        rw [step,if_neg hne] at ht
        omega
      have hP : P ∉ s := by
        intro hh
        obtain ⟨a,b,h⟩ := hlink P hh
        have sub : (univ : Finset ↥P.parts) ⊆ {a,b} := by
          intro z _
          obtain ⟨v,rfl⟩ := label_surjective P z
          simpa using h v
        have h2 := (card_le_card sub).trans (card_insert_le a {b})
        rw [card_univ,Fintype.card_coe,card_singleton] at h2
        omega
      refine ⟨insert P s,?_,?_,?_,?_⟩
      · intro Q hQ
        rcases mem_insert.mp hQ with rfl|hQ
        · exact hp
        exact hn' Q hQ
      · intro Q hQ R hR hne
        rcases mem_insert.mp hQ with heq|hq <;> rcases mem_insert.mp hR with her|hr
        · exact (hne (heq.trans her.symm)).elim
        · rw [heq]
          exact hlink R hr
        · rw [her]
          exact (hlink Q hq).symm
        · exact hl' Q hq R hr hne
      · rw [cells,sum_insert hP,← cells,hc',hc]
      · intro a b
        rw [changes,sum_insert hP,← changes,hs,hs',mul_add]
    · rw [not_nonempty_iff_eq_empty.mp hf]
      exact ⟨∅,by simp [span,cells,changes]⟩

#print axioms partition_system
end
end HalfCuts
