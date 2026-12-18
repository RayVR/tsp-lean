import TreeShore
import RepairInterval

/-!
# Three spanning trees with required edges

The upper bound applies to the edges between components.
The lower bound on use gives a second test in each component.
-/

namespace RailBridge

open Finset

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (d : V → I × I)

omit [Fintype I] [DecidableEq I] in
theorem tree_size (hall : Connected d univ) (F : Finset V)
    (h : F.card = repairRank d ∅ univ) :
    ∀ P ⊆ F, Connected d P → F ⊆ P := by
  intro P hp hc
  have hle := repair_rank_le (s := ∅) (F := P) hall (by simpa using hc) univ
  have he := eq_of_subset_of_card_le hp (by simpa [h] using hle)
  rw [he]

theorem minimum_tree_size [Nonempty I] (hall : Connected d univ)
    (F : Finset V) (hf : Connected d F)
    (h : ∀ P ⊆ F, Connected d P → F ⊆ P) :
    F.card = repairRank d ∅ univ := by
  have hle := repair_rank_le (s := ∅) (F := F) hall (by simpa using hf) univ
  obtain ⟨K,hk,hc,g,hg,hcard⟩ := cutFee_small_completion (ends := d) ∅ F (by simpa using hf)
  have hmin := card_le_card (h K (by simpa using hk) (by simpa using hc))
  have hr := labels_le_repair_rank (s := ∅) (P := univ) hall g (by simp)
  rw [inter_univ] at hle
  omega

theorem tree_cover_iff [Nonempty I] (hall : Connected d univ) (H : Finset V) :
    ((∀ P, 3 * repairRank d ∅ P ≤ 2 * P.card) ∧
      (∀ S : Finset I, S.Nonempty → (H.filter fun v => (d v).1 ∈ S ∧ (d v).2 ∈ S).card + 3 ≤ 3 * S.card)) ↔
    ∃ W : Fin 3 → Finset V, (∀ s, Connected d (W s)) ∧
      (∀ s, ∀ P ⊆ W s, Connected d P → W s ⊆ P) ∧ (∀ v, ∃ s, v ∉ W s) ∧
      (∀ v ∈ H, ∃ s, v ∈ W s) := by
  let b (v) : ℕ := if v ∈ H then 1 else 0
  let u (_ : V) : ℕ := 2
  have hu (P : Finset V) : (∑ v ∈ P, u v) = 2 * P.card := by simp [u,mul_comm]
  have hb (P : Finset V) : (∑ v ∈ Pᶜ, b v) = (H \ P).card := by
    simp only [b,← card_filter]
    congr 1
    ext v
    simp [and_comm]
  have hfit := repair_interval_iff (g := fun _ : Fin 3 => d) (fun _ => hall) (fun _ => ∅) b u
  have hr (P) : (∑ _s : Fin 3, repairRank d ∅ P) = 3 * repairRank d ∅ P := by simp
  simp only [hr,hu,hb,empty_union] at hfit
  constructor
  · rintro ⟨hup,hlo⟩
    have hh := tree_rank_lower d hall H hlo
    obtain ⟨W,hw,he,hm,hc⟩ := hfit.mp ⟨by intro e; simp [b,u]; split <;> decide,
      hup,fun P => by simpa only [add_comm] using hh P⟩
    refine ⟨W,hw,fun s => tree_size d hall _ (he s),?_,?_⟩
    · intro v
      by_contra! h
      simpa [copies,h,u] using hc v
    intro v hv
    by_contra! h
    simpa [b,hv,copies,h] using hm v
  rintro ⟨W,hw,hmin,hmiss,hcov⟩
  have hl (v) : b v ≤ copies W v := by
    by_cases hv : v ∈ H
    · obtain ⟨s,hs⟩ := hcov v hv
      have h := single_le_sum (s := univ) (f := fun t => if v ∈ W t then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ s)
      simpa [hs,b,hv,copies] using h
    simp [b,hv]
  have hc (v) : copies W v ≤ u v := by
    obtain ⟨s,hs⟩ := hmiss v
    have h := card_le_card (show (univ.filter fun t => v ∈ W t) ⊆ univ.erase s from by
      intro t ht
      exact mem_erase.mpr ⟨fun e => hs (e ▸ (mem_filter.mp ht).2),mem_univ _⟩)
    simpa [copies,u,← card_filter] using h
  obtain ⟨_,hr',hh⟩ := hfit.mpr ⟨W,hw,
    fun s => minimum_tree_size d hall _ (hw s) (hmin s),hl,hc⟩
  exact ⟨hr',tree_shore_lower d hall H (fun P => by simpa only [add_comm] using hh P)⟩

#print axioms tree_cover_iff

end RailBridge
