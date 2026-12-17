import LocalAveraging

/-!
# A decrease in dimension after four fixed labels

A double transposition splits a space into a positive and a negative part.
A conjugate gives a second split of the negative part.
One subspace keeps a vector that is missing from the target space.
-/

namespace EvenMoves
open Module Equiv Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [AddCommGroup E] [Module ℝ E]
  (ρ : Perm V →* Module.End ℝ E)

private theorem stable_slice {S T : Finset V} {U : Submodule ℝ E} (hs : S ⊆ T)
    (hU : Stable ρ S U) (g j : Perm V)
    (hg : ∀ r ∈ stabilizer T, Commute r g) (hj : ∀ r ∈ stabilizer T, Commute r j) :
    Stable ρ T (slice ρ U g j) := by
  rintro r hr x ⟨hx,hx₁,hx₂⟩
  have hu : r ∈ stabilizer S := ⟨hr.1,fun i hi => hr.2 i (hs hi)⟩
  have he (k : Perm V) (hc : Commute r k) (z : E) : ρ k (ρ r z) = ρ r (ρ k z) := by
    rw [← act_mul,← act_mul,hc.eq]
  exact ⟨hU r hu _ hx,by rw [he g (hg r hr),hx₁,map_neg],
    by rw [he j (hj r hr),he g (hg r hr),hx₂]⟩

theorem four_labels [FiniteDimensional ℝ E] {S : Finset V} {U W : Submodule ℝ E}
    (hU : Stable ρ S U) (a b c d : V) (ha : a ∉ S) (hb : b ∉ S)
    (hc : c ∉ S) (hd : d ∉ S) (hn : [a,b,c,d].Nodup)
    (x : E) (hx : x ∈ U) (hw : x - ρ (swap a b * swap c d) x ∉ W) :
    ∃ (T : Finset V) (L : Submodule ℝ E),
      T.card ≤ S.card + 4 ∧ L ≤ U ∧ Stable ρ T L ∧ ¬ L ≤ W ∧
      2 * finrank ℝ L ≤ finrank ℝ U := by
  let g := swap a b * swap c d
  let Q := [a,b,c,d].toFinset
  let T := S ∪ Q
  have hg : g ∈ stabilizer S := double_mem ha hb hc hd hn
  obtain ⟨_,hgg,h,hh,hout,hconj⟩ := conjugates a b c d hn
  have he : h ∈ stabilizer S := by
    refine ⟨hh,fun i hi => hout i ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl) <;> contradiction
  have hjs (j : Perm V) (hjr : j = h ∨ j = h⁻¹) : j ∈ stabilizer S :=
    hjr.elim (fun e => e.symm ▸ he) (fun e => e.symm ▸ (stabilizer S).inv_mem he)
  let y := x - ρ g x
  have hy : y ∈ U := U.sub_mem hx (hU g hg _ hx)
  have hgy : ρ g y = -y := by
    dsimp only [y]
    rw [map_sub,← act_mul,show g * g = 1 from hgg,map_one,Module.End.one_apply,neg_sub]
  have hcon (j : Perm V) (hjr : j = h ∨ j = h⁻¹) : j⁻¹*g*j ∈ stabilizer S :=
    (stabilizer S).mul_mem ((stabilizer S).mul_mem ((stabilizer S).inv_mem (hjs _ hjr)) hg)
      (hjs _ hjr)
  obtain ⟨j,hjr,hbad⟩ := slice_outside ρ hy hgy hw
    (fun j hj => hU _ (hcon j hj)) hgg hconj
  have hgcomm (r : Perm V) (hr : r ∈ stabilizer T) : Commute r g := by
    apply swap_commute
    all_goals apply hr.2; exact mem_union_right _ (by simp [Q])
  have hjcomm (r : Perm V) (hr : r ∈ stabilizer T) : Commute r j := by
    have hcomm : Commute r h := by
      apply Perm.Disjoint.commute
      intro i
      by_cases hq : i ∈ [a,b,c,d]
      · exact .inl (hr.2 i (mem_union_right _ (List.mem_toFinset.mpr hq)))
      · exact .inr (hout i hq)
    rcases hjr with rfl|rfl
    · exact hcomm
    · exact hcomm.inv_right
  refine ⟨T,slice ρ U g j,?_,fun _ hz => hz.1,
    stable_slice ρ subset_union_left hU g j hgcomm hjcomm,hbad,
    half_dimension ρ U g j (hU _ (hjs _ hjr))⟩
  exact (card_union_le S Q).trans (Nat.add_le_add_left (List.toFinset_card_le _) _)

#print axioms four_labels
end EvenMoves
