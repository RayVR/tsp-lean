import OmittedCuts
import CoreReserve
import ComponentBorders

/-!
# Six edges across cuts that divide `K`

The spare graph adds one copy of each edge in `Xᶜ`.
For each cut, the spare graph adds the edges of `Xᶜ` in that cut.
Each vertex in `K` has a minimum of two edges of `Xᶜ` in its cut.
Thus each cut that divides `K` has a minimum of six edges in the spare graph.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X : Finset E}

/-- In the spare graph, each cut between two sides that are not empty has four or more edges.
Each cut that divides `K` has six or more edges. -/
theorem spare_six (K : Finset V) (he : EvenState g X) (ho : EvenState g Xᶜ)
    (hm : ∀ v ∈ K, (Xᶜ ∩ border g {v}).Nonempty)
    (h4 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    (h6 : ∀ U : Finset V, 2 ≤ U.card → 2 ≤ (Uᶜ : Finset V).card → 6 ≤ (border g U).card) :
    let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
    (∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border h U).card) ∧
      ∀ U : Finset V, (K ∩ U).Nonempty → ¬ K ⊆ U → 6 ≤ (border h U).card := by
  intro h
  have hcard (U : Finset V) :
      (border h U).card = (border g U).card + (Xᶜ ∩ border g U).card := by
    have hsp := (spare_copies he).2 U
    have hsplit : (X ∩ border g U).card + (Xᶜ ∩ border g U).card = (border g U).card := by
      rw [← card_union_of_disjoint (disjoint_compl_right.mono inter_subset_left inter_subset_left),
        ← union_inter_distrib_right, union_compl, univ_inter]
    change (border h U).card + (X ∩ border g U).card = 2 * (border g U).card at hsp
    omega
  have htwo (v : V) (hv : v ∈ K) : 2 ≤ (Xᶜ ∩ border g {v}).card := by
    have hpos : 0 < (Xᶜ ∩ border g {v}).card := card_pos.mpr (hm v hv)
    obtain ⟨k, hk⟩ := even_inter_border ho {v}
    omega
  refine ⟨fun U hn hu => ?_, fun U hKU hnK => ?_⟩
  · have := h4 U hn hu
    have := hcard U
    omega
  · obtain ⟨u, hu⟩ := hKU
    obtain ⟨huK, huU⟩ := mem_inter.mp hu
    obtain ⟨w, hwK, hwU⟩ := not_subset.mp hnK
    have hUpos : 0 < U.card := card_pos.mpr ⟨u, huU⟩
    have hUcpos : 0 < (Uᶜ : Finset V).card := card_pos.mpr ⟨w, mem_compl.mpr hwU⟩
    have hU4 : 4 ≤ (border g U).card := h4 U ⟨u, huU⟩ (fun heq => hwU (heq ▸ mem_univ w))
    have hhc := hcard U
    by_cases hU2 : 2 ≤ U.card
    · by_cases hUc2 : 2 ≤ (Uᶜ : Finset V).card
      · have := h6 U hU2 hUc2
        omega
      · have hUw : ({w} : Finset V) = Uᶜ :=
          eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_compl.mpr hwU)) (by simp; omega)
        have hbw : border g U = border g {w} := by
          rw [← compl_border U, show univ \ U = Uᶜ by ext; simp, ← hUw]
        have := htwo w hwK
        rw [← hbw] at this
        omega
    · have hUu : ({u} : Finset V) = U :=
        eq_of_subset_of_card_le (singleton_subset_iff.mpr huU) (by simp; omega)
      have := htwo u huK
      rw [hUu] at this
      omega

#print axioms spare_six

/-- The red set has two edges at each vertex in `V ∖ K`.
A third connection on the core supplies the parity correction. -/
theorem balanced_sets (K : Finset V) (hne : K.Nonempty) (R B T : Finset E)
    (he : EvenState g univ)
    (hR : Connected g R) (hB : Connected g B)
    (ht : T ⊆ inside g K) (hj : Joins g T K)
    (hd : Disjoint R B) (hdt : Disjoint (R ∪ B) T)
    (hr : ∀ v ∉ K, (R ∩ border g {v}).card = 2) :
    ∃ Y : Finset E, Connected g Y ∧ EvenState g Y ∧ Connected g Yᶜ ∧ EvenState g Yᶜ := by
  obtain ⟨r, hrK⟩ := hne
  have hs : ∀ e ∈ T, (g e).1 ∈ K ∧ (g e).2 ∈ K := fun _ he => mem_inside.mp (ht he)
  have hf : ∀ f : V → Bool, (∀ e ∈ T, f (g e).1 = f (g e).2) →
      ∀ u ∈ K, ∀ v ∈ K, f u = f v := fun f h u hu v hv =>
    hj u hu v hv f fun e he => h e (mem_inter.mp he).1
  have hc := core_attachments K T R r hrK (connected_mono hR subset_union_left) hf
  obtain ⟨W, hw, hp⟩ := core_parity K T R T r hrK hs (port_parity K R hr) (Subset.refl T) hc
  obtain ⟨hRT, hBT⟩ := disjoint_union_left.mp hdt
  let Z : Fin 3 → Finset E := ![∅, ∅, T]
  have hZ : ∀ i, Z i ⊆ T := by intro i; fin_cases i <;> simp [Z]
  have hu : ∀ e, (∑ i, if e ∈ Z i then 1 else 0 : ℕ) ≤ 1 := by
    intro e
    rw [Fin.sum_univ_three]
    by_cases h : e ∈ T <;> simp [Z, h]
  obtain ⟨Y, -, -, hy⟩ := core_match R B T W hRT hBT hd he Z hZ
    (connected_mono hR subset_union_left) (connected_mono hB subset_union_left) hu hw
    (by simpa [Z] using hp)
  exact ⟨Y, hy⟩

#print axioms balanced_sets

/-- Four edges suffice on each core cut that has no omitted edge. -/
theorem spare_triple (K : Finset V) (hne : K.Nonempty)
    (he : EvenState g X) (ho : EvenState g Xᶜ)
    (hcov : Xᶜ ⊆ inside g K) (hm : ∀ v ∈ K, (Xᶜ ∩ border g {v}).Nonempty)
    (h4 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    (h6 : ∀ U : Finset V, 2 ≤ U.card → 2 ≤ (Uᶜ : Finset V).card → 6 ≤ (border g U).card)
    (hcut : ∀ U : Finset V, U.Nonempty → U ⊂ K → Disjoint Xᶜ (border g U) →
      4 ≤ (inside g K ∩ border g U).card) :
    let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
    ∃ R B T, Connected h R ∧ Connected h B ∧ T ⊆ inside h K ∧ Joins h T K ∧
      Disjoint R B ∧ Disjoint (R ∪ B) T := by
  intro h
  obtain ⟨h₄, h₆⟩ := spare_six K he ho hm h4 h6
  refine two_and_core K hne h₄ h₆ fun U hn hu => ?_
  have hc := lifted_cuts K hcov ho 4 (by decide) (fun _ => 0)
    (by simpa using hcut) U hn hu
  rcases hc with hc | hc
  · exact le_of_eq hc.1.symm
  · simpa [h] using hc

#print axioms spare_triple

/-- Balance at each vertex in `V ∖ K` suffices for three fixed tours. -/
theorem balanced_walks [Nontrivial V] (r : V) (K : Finset V) (hne : K.Nonempty)
    (he : EvenState g X) (hc : Connected g X)
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (h4 : ∀ v ∉ K, (border g {v}).card = 4 ∧ border g {v} ⊆ X)
    (hbal : let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
      ∃ R B T, Connected h R ∧ Connected h B ∧ T ⊆ inside h K ∧ Joins h T K ∧
        Disjoint R B ∧ Disjoint (R ∪ B) T ∧
        (∀ v ∉ K, (R ∩ border h {v}).card ≤ 2) ∧
        (∀ v ∉ K, (B ∩ border h {v}).card ≤ 2)) :
    ∃ L : Fin 3 → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 2 * ∑ e, c (g e).1 (g e).2 := by
  refine spare_completion r hc he K h4 ?_
  intro h hp hd
  obtain ⟨R, B, T, hR, hB, ht, hj, hdj, hdt, hr, hb⟩ := hbal
  have hI (e) : (h e).1 ∈ K ∨ (h e).2 ∈ K := by
    cases e with
    | inl e => exact hi e
    | inr e => exact hi e.val
  obtain ⟨S, hRS, hh, hSB, hs⟩ := star_load K R B hdj hI hd hr hb
  have hST : Disjoint S T :=
    (disjoint_union_left.mpr ⟨(disjoint_union_left.mp hdt).1,
      disjoint_compl_left.mono_right ht⟩).mono_left hh
  exact balanced_sets K hne S B T hp (connected_mono hR hRS) hB ht hj hSB
    (disjoint_union_left.mpr ⟨hST, (disjoint_union_left.mp hdt).2⟩) hs

#print axioms balanced_walks


end
end RailBridge.Uniform
