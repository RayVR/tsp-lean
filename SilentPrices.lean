import HammingCuts
import SilentCuts

/-!
# The price of a zero sum

Retain the cut prices with nonzero demand. Each other price uses
at least b units of the subtour objective for each unit of price.
If b exceeds two, every optimality certificate survives on the same face.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

open FractionalCuts CutObjectives TSPRealTours
variable {V I : Type} [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype I]
    {c x : V → V → ℝ} {b B : ℝ} {d : V → I → 𝔽}

/-- The loss at a projection is bounded by the unused part of the objective. -/
theorem hamming_loss (r : V) (hx : SubtourFeasible x)
    (hcut : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
      (∑ v ∈ S, d v) = 0 → b ≤ cutWeight x S)
    (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hB : 0 ≤ B) (hb : ∀ y, SubtourFeasible y → B ≤ objective c y) :
    ∃ H : AddGroupSeminorm (Option I × V → 𝔽), Hamming H ∧ Short c H (block I) ∧
      let A := H (∑ v, (block I v).linear (d v))
      b * (B - A) ≤ 2 * (objective c x - A) := by
  obtain ⟨p,hp,he,hc⟩ := cut_packing r hs hz hn ht hB hb
  obtain ⟨H,hH,hshort,hval⟩ := project_packing d hp hc
  let F := univ.filter fun S : Side r => (∑ v ∈ S.val, d v) ≠ 0
  have hu : (∑ S, p S * cutWeight x S.val) ≤ objective c x := by
    simp_rw [← objective_delta hx.symm,← objective_mul]
    rw [← objective_sum]
    exact HalfCuts.objective_mono hx hc
  have hf : 2 * ∑ S ∈ F, p S ≤ ∑ S ∈ F, p S * cutWeight x S.val := by
    rw [mul_sum]
    refine sum_le_sum fun S _ => ?_
    rw [mul_comm]
    have hs' : S.val ≠ univ := fun h => S.property.2 (h.symm ▸ mem_univ _)
    exact mul_le_mul_of_nonneg_left (hx.subtour _ S.property.1 hs') (hp S)
  have hg : b * ∑ S ∈ Fᶜ, p S ≤ ∑ S ∈ Fᶜ, p S * cutWeight x S.val := by
    rw [mul_sum]
    refine sum_le_sum fun S hS => ?_
    rw [mul_comm]
    have hd : (∑ v ∈ S.val, d v) = 0 := by simpa [F] using hS
    exact mul_le_mul_of_nonneg_left
      (hcut _ S.property.1 ⟨r,mem_compl.mpr S.property.2⟩ hd) (hp S)
  refine ⟨H,hH,hshort,?_⟩
  change H _ = 2 * ∑ S ∈ F, p S at hval
  dsimp only
  rw [hval,← he,← sum_add_sum_compl F]
  rw [← sum_add_sum_compl F] at hu
  linarith only [hf,hg,hu]

/-- A fixed demand on the cities retains the optimum for every cost minimized at x. -/
theorem tight_hamming (r : V) (hd : (∑ v, d v) = 0)
    (hcut : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
      (∑ v ∈ S, d v) = 0 → b ≤ cutWeight x S) (hb : 2 < b)
    (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hx : IsLPOptimum c x) :
    ∃ H : AddGroupSeminorm (Option I × V → 𝔽), Hamming H ∧ Short c H (block I) ∧
      H (∑ v, (block I v).linear (d v)) = objective c x := by
  classical
  have hB : 0 ≤ objective c x := mul_nonneg (by norm_num)
    (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hn i j) (hx.1.nonneg i j))
  obtain ⟨H,hH,hshort,h⟩ := hamming_loss r hx.1 hcut hs hz hn ht hB hx.2
  refine ⟨H,hH,hshort,le_antisymm (hH.bound r hshort hd hx.1) ?_⟩
  exact le_of_not_gt fun he =>
    not_lt_of_ge h (mul_lt_mul_of_pos_right hb (sub_pos.mpr he))

#print axioms hamming_loss
#print axioms tight_hamming

/-- At a fixed subtour point the same bits work on its full cone of optimal costs. -/
theorem projected_optima (r : V) (hx : SubtourFeasible x) {h : ℕ} (hh : 2 < h)
    (I : Type) [Fintype I] (hi : Fintype.card V ^ h ≤ 2 ^ Fintype.card I) :
    ∃ d : V → I → 𝔽, (∑ v, d v) = 0 ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) → IsLPOptimum c x →
        ∃ L H : AddGroupSeminorm (Option I × V → 𝔽),
          Short c L (block I) ∧ Short c H (block I) ∧ Hamming H ∧
          let T := ∑ v, (block I v).linear (d v)
          H T = objective c x ∧ ∃ l, IsTour r l ∧ pathCost c r l r ≤ L T + 4 / h * H T := by
  obtain ⟨d,hd,hl⟩ := light_cut_labels r hx h I hi
  have hc (S : Finset V) (hs : S.Nonempty) (ht : Sᶜ.Nonempty) (he : (∑ v ∈ S, d v) = 0) :
      (h:ℝ) ≤ cutWeight x S := le_of_not_ge fun hw => hl S hs ht hw he
  have hh' : (2:ℝ) < h := by exact_mod_cast hh
  refine ⟨d,hd,fun c hs hz hn ht hopt => ?_⟩
  obtain ⟨H,hH,hb,he⟩ := tight_hamming r hd hc hh' hs hz hn ht hopt
  obtain ⟨L,hL,l,htour,hcost⟩ :=
    silent_cut_tour r hd (by linarith : (0:ℝ) < h) hx.nonneg hc hs hz hn ht
  exact ⟨L,H,hL,hb,hH,he,l,htour,by rwa [he]⟩

#print axioms projected_optima

end
end RailBridge.Transport
