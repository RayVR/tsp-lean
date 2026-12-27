import RepairTours
import PartitionCharge
import EvenComponents
import TripleParityJoin

/-!
# Three connected edge sets from vertex charges

For each nonempty proper shore, the cut size plus the charge on that shore is at least six.
The total charge on all vertices is six or less.
These bounds give three disjoint connected spanning edge sets.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

omit [DecidableEq E] in
private theorem border_eq_filter_ne (f : V → V) (j : V) :
    border g (univ.filter fun v => f v = j) =
      univ.filter fun e => decide (f (g e).1 = j) ≠ decide (f (g e).2 = j) := by
  ext e
  by_cases h1 : f (g e).1 = j <;> by_cases h2 : f (g e).2 = j <;> simp [border, h1, h2]

private theorem spare_cut_rank [Nonempty V] (hall : Connected g univ) (a : V → ℕ)
    (ha : ∑ v, a v ≤ 6)
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ univ →
      6 ≤ (border g U).card + ∑ v ∈ U, a v) (P : Finset E) :
    3 * repairRank g ∅ P ≤ P.card := by
  obtain ⟨f, hf, he⟩ := repair_rank_labels hall ∅ P
  by_cases h : (univ.image f).card ≤ 1
  · omega
  have hsub : (univ.filter fun e => f (g e).1 ≠ f (g e).2) ⊆ P := by
    intro e he
    exact Classical.byContradiction fun hn => (mem_filter.mp he).2 (hf e (Or.inr hn))
  have hh := card_le_card hsub
  have hpart := partition_edges g f 6 a (by
    intro j hj ho
    let U := univ.filter fun v => f v = j
    obtain ⟨u, _, hu⟩ := mem_image.mp hj
    obtain ⟨w, hw⟩ := ho
    have hne : U.Nonempty := ⟨u, mem_filter.mpr ⟨mem_univ u, hu⟩⟩
    have hnu : U ≠ univ := fun hU => by
      have hwU : w ∈ U := by rw [hU]; exact mem_univ w
      exact hw (mem_filter.mp hwU).2
    have hb := hcut U hne hnu
    rwa [border_eq_filter_ne] at hb) (by omega)
  omega

/-- Give three connected edge sets that use each edge one time or less. -/
theorem spare_rank (hall : Connected g univ) (a : V → ℕ) (ha : ∑ v, a v ≤ 6)
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ univ →
      6 ≤ (border g U).card + ∑ v ∈ U, a v) :
    ∃ W : Fin 3 → Finset E, (∀ j, Connected g (W j)) ∧
      ∀ e, (∑ j, if e ∈ W j then 1 else 0 : ℕ) ≤ 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun _ => ∅, fun _ _ _ u => isEmptyElim u, fun _ => by simp⟩
  obtain ⟨W, hW, hu⟩ := repair_pack (g := fun _ : Fin 3 => g) (b := fun _ => 1)
    (S := fun _ => ∅) (fun _ => hall) fun P => by
      simpa using spare_cut_rank hall a ha hcut P
  exact ⟨W, fun j => by simpa using hW j, hu⟩

#print axioms spare_rank

end
end RailBridge.Uniform

/-!
# Even connected subset with an even connected complement

Suppose an even graph has three disjoint connected spanning edge sets `W 0`, `W 1`, and `W 2`.
Select edges in `W 2` so that their parity is the same as the parity of `W 0`.
The union with `W 0` is connected and even.
The complement contains `W 1` and is also connected and even.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

omit [Fintype E] in
private lemma disjoint_of_sum_le_one {W : Fin 3 → Finset E}
    (hu : ∀ e, (∑ j, if e ∈ W j then 1 else 0 : ℕ) ≤ 1) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (W i) (W j) := by
  rw [disjoint_left]
  intro e hi hj
  have h := hu e
  rw [Fin.sum_univ_three] at h
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

omit [DecidableEq V] in
/-- Give the first two spanning sets different colors and make each color even. -/
theorem spare_parity (heven : EvenState g univ) (W : Fin 3 → Finset E)
    (hc : ∀ j, Connected g (W j))
    (hu : ∀ e, (∑ j, if e ∈ W j then 1 else 0 : ℕ) ≤ 1) :
    ∃ S : Finset E, W 0 ⊆ S ∧ W 1 ⊆ Sᶜ ∧
      Connected g S ∧ EvenState g S ∧ Connected g Sᶜ ∧ EvenState g Sᶜ := by
  let L : (V → ZMod 2) → ZMod 2 := fun f => ∑ e ∈ W 0, (f (g e).1 + f (g e).2)
  have hL_add : ∀ f₁ f₂, L (f₁ + f₂) = L f₁ + L f₂ := fun f₁ f₂ => by
    simp only [L, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by ring
  have hL_const : L (fun _ => 1) = 0 := by simp [L, zmod_two_double]
  obtain ⟨R, hR⟩ := subset_parity_exists (fun e : ↥(W 2) => g e.val)
    (fun f hf => hc 2 f fun e he => hf ⟨e, he⟩) L hL_add hL_const
  let R' : Finset E := R.map ⟨Subtype.val, Subtype.val_injective⟩
  have hR'_sub : R' ⊆ W 2 := fun _ he => by
    rcases mem_map.mp he with ⟨x, _, rfl⟩
    exact x.2
  have h02 : Disjoint (W 0) R' :=
    (disjoint_of_sum_le_one hu (by decide : (0 : Fin 3) ≠ 2)).mono_right hR'_sub
  have hSe : EvenState g (W 0 ∪ R') := fun f => by
    rw [sum_union h02]
    simpa [R', hR f, L] using zmod_two_double (L f)
  have hW1_sub : W 1 ⊆ (W 0 ∪ R')ᶜ :=
    (disjoint_union_right.mpr
      ⟨disjoint_of_sum_le_one hu (by decide : (1 : Fin 3) ≠ 0),
       (disjoint_of_sum_le_one hu (by decide : (1 : Fin 3) ≠ 2)).mono_right hR'_sub⟩).le_compl_right
  refine ⟨W 0 ∪ R', subset_union_left, hW1_sub, connected_mono (hc 0) subset_union_left, hSe,
    connected_mono (hc 1) hW1_sub, fun f => ?_⟩
  have htot := sum_add_sum_compl (W 0 ∪ R') (fun e => f (g e).1 + f (g e).2)
  rw [hSe f, zero_add] at htot
  exact htot.trans (heven f)

#print axioms spare_parity

end
end RailBridge.Uniform

/-!
# Two tours from the remaining edges

Every cut of size four must divide a set of at most three vertices.
Two units at each such vertex suffice for the partition bound.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

lemma even_connected_tour [Nontrivial V] {F : Type} [DecidableEq F]
    {h : F → V × V} (r : V) {T : Finset F} (he : EvenState h T) (hc : Connected h T) :
    ∃ l, IsTour r l ∧ ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) → pathCost c r l r ≤ ∑ e ∈ T, c (h e).1 (h e).2 := by
  obtain ⟨l, hl, hcost⟩ := parity_completion_tour (F := (∅ : Finset F)) r he (by simpa using hc)
  exact ⟨l, hl, fun c hs hd ht => by simpa using hcost c hs hd ht⟩

theorem two_spare_tours [Nontrivial V] (r : V) (he : EvenState g univ)
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    (T : Finset V) (ht : T.card ≤ 3)
    (hit : ∀ U : Finset V, (border g U).card = 4 → ∃ v ∈ U, v ∈ T) :
    ∃ L : Bool → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ ∑ e, c (g e).1 (g e).2 := by
  have hall : Connected g univ := by
    intro z hz i j
    by_contra hi
    let U := univ.filter fun v => z v = z i
    have hu : U ≠ univ := fun h => hi (mem_filter.mp (h.symm ▸ mem_univ j : j ∈ U)).2.symm
    have h := hcut U ⟨i, by simp [U]⟩ hu
    have h0 : border g U = ∅ := by
      ext e
      simp [mem_border, U, hz e (mem_univ _)]
    simp [h0] at h
  let a := fun v => if v ∈ T then 2 else 0
  have ha : ∑ v, a v ≤ 6 := by
    simp only [a, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul]
    omega
  have hwide (U : Finset V) (hn : U.Nonempty) (hu : U ≠ univ) :
      6 ≤ (border g U).card + ∑ v ∈ U, a v := by
    have h4 := hcut U hn hu
    obtain ⟨n, hn'⟩ := even_border he U
    by_cases hs : 6 ≤ (border g U).card
    · omega
    obtain ⟨v, hv, hvT⟩ := hit U (by omega)
    have hpos := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hv
    rw [show a v = 2 from if_pos hvT] at hpos
    omega
  obtain ⟨W, hW, hw⟩ := spare_rank hall a ha hwide
  obtain ⟨S, _, _, hs, hp, ht', hu⟩ := spare_parity he W hW hw
  obtain ⟨l, hl, pl⟩ := even_connected_tour r hp hs
  obtain ⟨k, hk, pk⟩ := even_connected_tour r hu ht'
  refine ⟨fun b => if b then l else k, ?_, fun c cs cz ct => ?_⟩
  · intro b
    cases b <;> assumption
  · rw [Fintype.sum_bool, ← sum_add_sum_compl S (fun e => c (g e).1 (g e).2)]
    exact add_le_add (pl c cs cz ct) (pk c cs cz ct)

#print axioms even_connected_tour
#print axioms two_spare_tours


end
end RailBridge.Uniform
