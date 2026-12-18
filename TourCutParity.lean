import TourHull
import CutObjectives
import RankOneIdentity

/-!
# Cut weights of tours

If each shore has two or more cities, tours with two and four crossings exist.
The number of crossings is always even.
-/

namespace TourHull
open Finset FractionalCuts TSPRealTours SelectedCutTours CutObjectives TourDecomposition HalfCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem two_blocks (S : Finset V) {a b z : V} {p q : List V}
    (ha : a ∈ S) (hp : ∀ v ∈ p, v ∈ S)
    (hb : b ∉ S) (hq : ∀ v ∈ q, v ∉ S) (hz : z ∈ S) :
    crossing (fun v => decide (v ∈ S)) a (p ++ b :: q) z = 2 := by
  induction p generalizing a with
  | nil =>
    have h : crossing (fun v => decide (v ∈ S)) b q z = 1 := by
      clear hp
      induction q generalizing b with
      | nil => simp [crossing, hb, hz]
      | cons c q ih =>
        have hc := hq c (by simp)
        have ht := ih hc (fun v hv => hq v (List.mem_cons_of_mem _ hv))
        simp [crossing, hb, hc, ht]
    simp [crossing, ha, hb, h]
  | cons c p ih =>
    have hc := hp c (by simp)
    have ht := ih hc (fun v hv => hp v (List.mem_cons_of_mem _ hv))
    simp [crossing, ha, hc, ht]

/-- The two counts occur at the same cut. A change in the position of one city gives the second tour. -/
theorem cut_two_and_four (r : V) (S : Finset V) (hs : large S) :
    (∃ x ∈ points r, cutWeight x S = 2) ∧ (∃ x ∈ points r, cutWeight x S = 4) := by
  obtain ⟨a, ha⟩ := hs.proper.1
  obtain ⟨hS, hSc⟩ := hs
  have hn : 3 ≤ Fintype.card V := by rw [← card_add_card_compl S]; omega
  obtain ⟨b, p, hp⟩ := List.exists_cons_of_length_pos
    (show 0 < (S.erase a).toList.length by rw [length_toList, card_erase_of_mem ha]; omega)
  obtain ⟨c, q, hq⟩ := List.exists_cons_of_length_pos
    (show 0 < Sᶜ.toList.length by rw [length_toList]; omega)
  obtain ⟨d, t, rfl⟩ := List.exists_cons_of_length_pos
    (show 0 < q.length by have := length_toList Sᶜ; rw [hq, List.length_cons] at this; omega)
  have hl (v) : v ∈ b :: p ↔ v ≠ a ∧ v ∈ S := by rw [← hp, mem_toList, mem_erase]
  have hr (v) : v ∈ c :: d :: t ↔ v ∉ S := by rw [← hq, mem_toList, mem_compl]
  have ht : IsTour a ((b :: p) ++ c :: d :: t) := by
    rw [← hp, ← hq]
    refine ⟨List.Nodup.append (nodup_toList _) (nodup_toList _) ?_, by simp [ha], ?_⟩
    · intro v hv hw
      exact (mem_compl.mp (mem_toList.mp hw)) (mem_of_mem_erase (mem_toList.mp hv))
    · intro v
      by_cases h : v = a <;> by_cases h' : v ∈ S <;> simp [h, h']
  have hperm : ((b :: p) ++ c :: d :: t).Perm (c :: ((b :: p) ++ d :: t)) :=
    List.perm_middle
  have ht' : IsTour a (c :: ((b :: p) ++ d :: t)) :=
    ⟨hperm.nodup_iff.mp ht.1, fun h => ht.2.1 (hperm.mem_iff.mpr h),
      fun v => (ht.2.2 v).imp_right hperm.mem_iff.mp⟩
  have point {l : List V} (h : IsTour a l) :
      ∃ x ∈ points r,
        cutWeight x S = (crossing (fun v => decide (v ∈ S)) a l a : ℝ) := by
    obtain ⟨m, hm, hcost⟩ := SelectedCutTours.reanchor r a h
    obtain ⟨x, hx, ho⟩ := mem_of_tour hn hm
    refine ⟨x, hx, ?_⟩
    rw [← objective_delta hx.1.symm, ho _ (delta_symm S), hcost]
    exact (crossing_eq_pathCost (fun v => decide (v ∈ S)) a a l).symm
  have hleft (v) (h : v ∈ b :: p) := ((hl v).mp h).2
  have hright (v) (h : v ∈ d :: t) := (hr v).mp (List.mem_cons_of_mem _ h)
  have hb := hleft b (by simp)
  have hc := (hr c).mp (by simp)
  obtain ⟨x, hx, hcx⟩ := point ht
  obtain ⟨y, hy, hcy⟩ := point ht'
  refine ⟨⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩
  · rw [hcx, two_blocks S ha hleft hc hright ha]
    norm_num
  · have he := two_blocks S (p := p) (q := t) hb
      (fun v h => hleft v (List.mem_cons_of_mem _ h)) (hright d (by simp))
      (fun v h => hright v (List.mem_cons_of_mem _ h)) ha
    rw [hcy]
    simp [crossing, ha, hb, hc, he]

/-- The cut weight of a tour is a positive even integer. -/
theorem point_cut_even {r : V} {x : V → V → ℝ} (hx : x ∈ points r)
    {S : Finset V} (hs : large S) :
    ∃ k : ℕ, 0 < k ∧ cutWeight x S = 2 * (k : ℝ) := by
  obtain ⟨l, _, ho⟩ := hx.2.2
  let s := fun v => decide (v ∈ S)
  have he : cutWeight x S = 2 * (up s r l r : ℝ) := by
    rw [← objective_delta hx.1.symm, ho _ (delta_symm S)]
    have h := crossing_eq_pathCost s r r l
    rw [closed_crossing, Nat.cast_mul, Nat.cast_ofNat] at h
    exact h.symm
  refine ⟨_, ?_, he⟩
  have hlo := hx.1.subtour S hs.proper.1 hs.proper.2
  rw [he] at hlo
  exact_mod_cast (show 0 < (up s r l r : ℝ) by linarith)

#print axioms cut_two_and_four
#print axioms point_cut_even

end
end TourHull
