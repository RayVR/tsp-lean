import FivePorts
import GapGraph

/-!
# Pure sites on a five-port network

An active cut with even port counts and a maximum of two mixed sites has
three or more pure sites of each color.
-/

namespace CircuitSwitch

open Finset
open scoped Classical

private def activeNeighbor {I E : Type} (q : (I × Fin 5) ≃ (E × Bool))
    (i : I) (k : Fin 4) : I :=
  (q.symm ((q (i, step k)).1, !(q (i, step k)).2)).1

private theorem activeNeighbor_ne {I E : Type} {q : (I × Fin 5) ≃ (E × Bool)}
    (hs : Simple (fun z => (q.symm z).1)) (i : I) (k : Fin 4) :
    activeNeighbor q i k ≠ i := by
  unfold activeNeighbor
  rcases h : q (i, step k) with ⟨e, c⟩
  have hi : i = (q.symm (e, c)).1 := by
    rw [← h, Equiv.symm_apply_apply]
  rw [hi]
  cases c
  · exact (hs.no_loop e).symm
  · exact hs.no_loop e

private theorem activeNeighbor_injective {I E : Type} {q : (I × Fin 5) ≃ (E × Bool)}
    (hs : Simple (fun z => (q.symm z).1)) (i : I) :
    Function.Injective (activeNeighbor q i) := by
  intro k₁ k₂ h
  have hq : q (i, step k₁) = q (i, step k₂) :=
    hs (Prod.ext (by simp) h)
  have hstep : step k₁ = step k₂ := congrArg Prod.snd (q.injective hq)
  exact Fin.ext (by simpa [step] using congrArg Fin.val hstep)

private theorem activeNeighbor_rail {I E : Type} {q : (I × Fin 5) ≃ (E × Bool)} {M : Finset E}
    (hm : Marked q M) (i : I) (k : Fin 4) :
    ∃ l : Fin 4, active q (activeNeighbor q i k) l = active q i k := by
  have hne : step k ≠ 0 := by
    intro h0
    have hv := congrArg Fin.val h0
    simp [step] at hv
  have hnotM : (q (i, step k)).1 ∉ M := fun hM => hne ((hm i (step k)).mp hM)
  obtain ⟨j, l, hjl⟩ := hm.single (q (i, step k)).1 (!(q (i, step k)).2) hnotM
  have hj : activeNeighbor q i k = j := by
    unfold activeNeighbor
    rw [← hjl, Equiv.symm_apply_apply]
  refine ⟨l, ?_⟩
  rw [hj, active, hjl]
  rfl

private theorem flat_eq_of_exists {x : Fin 4 → Bool} {b : Bool}
    (hf : Flat x) (hex : ∃ k, x k = b) (k : Fin 4) : x k = b := by
  have hall : ∀ m : Fin 4, x m = x 0 := by
    intro m
    fin_cases m
    · rfl
    · exact hf.1.symm
    · exact hf.2.1.symm
    · exact hf.2.2.symm
  obtain ⟨k₀, hk₀⟩ := hex
  rw [hall k, ← hall k₀, hk₀]

private theorem two_ports_of_even {x : Fin 4 → Bool} {b : Bool}
    (he : Even (ones x)) (hex : ∃ k, x k = b) :
    2 ≤ (univ.filter fun k : Fin 4 => x k = b).card := by
  have hpos : 0 < (univ.filter fun k : Fin 4 => x k = b).card := by
    obtain ⟨k, hk⟩ := hex
    exact card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, hk⟩⟩
  have htrue : (univ.filter fun k : Fin 4 => x k = true).card = ones x := by
    rw [ones, card_filter]
    rfl
  obtain ⟨m, hm⟩ := he
  cases b
  · have hsum :
        (univ.filter fun k : Fin 4 => x k = false).card +
          (univ.filter fun k : Fin 4 => x k = true).card = 4 := by
      have hcomp :
          (univ.filter fun k : Fin 4 => x k = false) =
            (univ.filter fun k : Fin 4 => x k = true)ᶜ := by
        ext k
        simp
      rw [hcomp, card_compl, Fintype.card_fin]
      have hle : (univ.filter fun k : Fin 4 => x k = true).card ≤ 4 := by
        simpa using card_le_univ (univ.filter fun k : Fin 4 => x k = true)
      omega
    omega
  · omega

/-- Three or more sites have all four active ports of color `b`. -/
theorem Marked.three_pure {I E : Type} [Fintype I] [DecidableEq I] [DecidableEq E] [Fintype E]
    {q : (I × Fin 5) ≃ (E × Bool)} {M : Finset E}
    (hm : Marked q M) (hs : Simple (fun z => (q.symm z).1))
    (g : E → Bool) (hg : ActiveCut (active q) g)
    (he : ∀ i, Even (ones (g ∘ active q i)))
    (hx : (univ.filter fun i => ¬Flat (g ∘ active q i)).card ≤ 2)
    (b : Bool) : 3 ≤ (univ.filter fun i => ∀ k, g (active q i k) = b).card := by
  let S := univ.filter fun i : I => ∃ k : Fin 4, g (active q i k) = b
  let X := univ.filter fun i : I => ¬Flat (g ∘ active q i)
  let P := univ.filter fun i : I => ∀ k : Fin 4, g (active q i k) = b
  have hSPX : S ⊆ P ∪ X := by
    intro i hi
    rw [mem_union]
    by_cases hf : Flat (g ∘ active q i)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ i, flat_eq_of_exists hf (mem_filter.mp hi).2⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ i, hf⟩)
  have hcard_S : S.card ≤ P.card + X.card :=
    (card_le_card hSPX).trans (card_union_le P X)
  have hgrow : ∀ i ∈ S, ∀ K : Finset (Fin 4),
      (∀ k ∈ K, g (active q i k) = b) → K.card + 1 ≤ S.card := by
    intro i hi K hK
    have hsub : insert i (K.image (activeNeighbor q i)) ⊆ S := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj'
      · exact hi
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hj'
        obtain ⟨l, hl⟩ := activeNeighbor_rail hm i k
        exact mem_filter.mpr ⟨mem_univ _, l, by rw [hl, hK k hk]⟩
    have hni : i ∉ K.image (activeNeighbor q i) := by
      intro hmem
      obtain ⟨k, _, hk⟩ := mem_image.mp hmem
      exact activeNeighbor_ne hs i k hk
    have hle := card_le_card hsub
    rw [card_insert_of_not_mem hni,
      card_image_of_injective K (activeNeighbor_injective hs i)] at hle
    exact hle
  have hS_nonempty : S.Nonempty := by
    obtain ⟨i, j, k, l, hne⟩ := hg
    by_cases hi : g (active q i k) = b
    · exact ⟨i, mem_filter.mpr ⟨mem_univ i, k, hi⟩⟩
    · refine ⟨j, mem_filter.mpr ⟨mem_univ j, l, ?_⟩⟩
      cases hb : b <;> cases h1 : g (active q i k) <;> cases h2 : g (active q j l) <;>
        simp [hb, h1, h2] at hi hne ⊢
  obtain ⟨i₀, hi₀⟩ := hS_nonempty
  have hS3 : 3 ≤ S.card := by
    have h2 := two_ports_of_even (he i₀) (mem_filter.mp hi₀).2
    have h3 := hgrow i₀ hi₀ (univ.filter fun k : Fin 4 => (g ∘ active q i₀) k = b)
      (fun k hk => (mem_filter.mp hk).2)
    omega
  have hP_pos : 0 < P.card := by
    change X.card ≤ 2 at hx
    omega
  obtain ⟨p, hp⟩ := card_pos.mp hP_pos
  have hp_all : ∀ k : Fin 4, g (active q p k) = b := (mem_filter.mp hp).2
  have hpS : p ∈ S := mem_filter.mpr ⟨mem_univ p, 0, hp_all 0⟩
  have hS5 : 5 ≤ S.card := by
    have h5 := hgrow p hpS univ (fun k _ => hp_all k)
    simpa using h5
  change X.card ≤ 2 at hx
  change 3 ≤ P.card
  omega

#print axioms Marked.three_pure

end CircuitSwitch
