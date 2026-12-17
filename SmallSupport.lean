import EvenMoves
import FourLabels

/-!
# A dimension bound for invariant subspaces

Two disjoint swaps detect a vector that is missing from the target space.
Four more fixed labels then suffice to decrease the dimension by a factor of two.
-/

namespace EvenMoves
open Module Equiv Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [AddCommGroup E] [Module ℝ E]
  (ρ : Perm V →* Module.End ℝ E)

private theorem detect {S : Finset V} {m : ℕ} {U W : Submodule ℝ E}
    (hcard : S.card + 5 ≤ Fintype.card V) (hs : S.card ≤ m) (hU : Stable ρ S U)
    (hlocal : ∀ x ∈ U, Local ρ m x → x ∈ W) (hbad : ¬ U ≤ W) :
    ∃ a b c d : V, a ∉ S ∧ b ∉ S ∧ c ∉ S ∧ d ∉ S ∧ [a,b,c,d].Nodup ∧
      ∃ x ∈ U, x - ρ (swap a b * swap c d) x ∉ W := by
  by_contra hn
  push_neg at hn
  apply hbad
  apply average_mem ρ hs hU hlocal
  intro g hg
  let p := fun r : Perm V => ∀ x ∈ U, ρ r x ∈ U ∧ x - ρ r x ∈ W
  have h : p g := by
    apply double_induction S hcard p _ _ g hg.1 hg.2
    · intro x hx
      simp [hx]
    · intro a b c d ha hb hc hd hq r hr x hx
      obtain ⟨hy,hz⟩ := hr x hx
      rw [act_mul]
      refine ⟨hU _ (double_mem ha hb hc hd hq) _ hy,?_⟩
      simpa only [sub_add_sub_cancel] using
        W.add_mem hz (hn a b c d ha hb hc hd hq (ρ r x) hy)
  exact fun x hx => (h x hx).2

variable [FiniteDimensional ℝ E]

private theorem dimension_lower {m : ℕ} {W : Submodule ℝ E} (k : ℕ) {S : Finset V}
    {U : Submodule ℝ E} (hcard : S.card + 4*k + 1 ≤ Fintype.card V)
    (hs : S.card + 4*k ≤ m + 4) (hU : Stable ρ S U)
    (hlocal : ∀ x ∈ U, Local ρ m x → x ∈ W) (hbad : ¬ U ≤ W) :
    2^k ≤ finrank ℝ U := by
  induction k generalizing S U with
  | zero =>
    rw [pow_zero]
    by_contra! hh
    have he : U = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact hbad (he ▸ bot_le)
  | succ k ih =>
    obtain ⟨a,b,c,d,ha,hb,hc,hd,hn,x,hx,hw⟩ :=
      detect ρ (by omega) (by omega) hU hlocal hbad
    obtain ⟨T,L,ht,hle,hL,hbadL,hhalf⟩ := four_labels ρ hU a b c d ha hb hc hd hn x hx hw
    have hl : 2^k ≤ finrank ℝ L :=
      ih (by omega) (by omega) hL (fun y hy => hlocal y (hle hy)) hbadL
    rw [pow_succ]
    omega

/-- Vectors of small support span each small invariant space. -/
theorem small_support {k : ℕ} (hcard : 4*k + 1 ≤ Fintype.card V)
    (U : Submodule ℝ E) (hU : Stable ρ ∅ U) (hd : finrank ℝ U < 2^k) :
    U ≤ Submodule.span ℝ {x | x ∈ U ∧ Local ρ (4*k) x} := by
  by_contra hbad
  apply not_le_of_gt hd
  apply dimension_lower ρ (m := 4*k) k (S := ∅) _ _ hU _ hbad
  · simpa using hcard
  · simp
  · exact fun x hx hl => Submodule.subset_span ⟨hx,hl⟩

#print axioms small_support
end EvenMoves
