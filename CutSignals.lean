import LightCuts
import BinaryTransport

/-!
# One balanced demand for all light cuts

Give each city a binary vector. When a new city completes a shore,
only one value at that city can make the sum on the shore zero.
The root then balances the sum without a change on the specified shores.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

open FractionalCuts
variable {V I : Type} [DecidableEq V] {r : V}

private theorem assign [Fintype I] {F : Finset (Side r)}
    (hF : F.card < 2 ^ Fintype.card I) (U : Finset V) :
    ∃ d : V → I → 𝔽, ∀ A ∈ F, A.val ⊆ U → (∑ v ∈ A.val, d v) ≠ 0 := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨0,fun A _ he => (A.property.1.ne_empty (subset_empty.mp he)).elim⟩
  | @insert i U _ ih =>
    obtain ⟨d,hd⟩ := ih
    let B := F.image fun A => ∑ v ∈ A.val, d v
    have hh : B.card < (univ : Finset (I → 𝔽)).card := by
      simpa only [card_univ,Fintype.card_fun,ZMod.card] using
        (show B.card ≤ F.card from card_image_le).trans_lt hF
    obtain ⟨a,_,ha⟩ := exists_of_ssubset (show B ⊂ univ from ⟨subset_univ _,fun hs => not_le.mpr hh (card_le_card hs)⟩)
    refine ⟨fun v => d v + if i = v then a else 0, fun A hA hU => ?_⟩
    rw [sum_add_distrib,sum_ite_eq]
    by_cases hi : i ∈ A.val
    · rw [if_pos hi]
      intro he
      apply ha
      refine mem_image.mpr ⟨A,hA,?_⟩
      funext j
      apply sub_eq_zero.mp
      rw [CharTwo.sub_eq_add]
      exact congrFun he j
    rw [if_neg hi,add_zero]
    exact hd A hA (fun j hj => (mem_insert.mp (hU hj)).resolve_left (by rintro rfl; contradiction))

variable [Fintype V] {x : V → V → ℝ}

/-- Every proper shore of weight at most h has a nonzero sum of labels. -/
theorem light_cut_labels (r : V) (hx : SubtourFeasible x) (h : ℕ) (I : Type) [Fintype I]
    (hi : Fintype.card V ^ h ≤ 2 ^ Fintype.card I) :
    ∃ d : V → I → 𝔽, (∑ v, d v) = 0 ∧
      ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → cutWeight x S ≤ h →
        (∑ v ∈ S, d v) ≠ 0 := by
  classical
  let F := univ.filter fun A : Side r => cutWeight x A.val ≤ h
  have hF := light_cut_count hx F h (fun _ hA => (mem_filter.mp hA).2)
  obtain ⟨a,ha⟩ := assign (I := I) (hF.trans_le hi) univ
  let d (v : V) := a v + if r = v then ∑ u, a u else 0
  have hd : ∑ v, d v = 0 := by
    simp only [d,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
    funext i
    exact CharTwo.add_self_eq_zero _
  have hside (S : Finset V) (hs : S.Nonempty) (hr : r ∉ S) (hc : cutWeight x S ≤ h) :
      (∑ v ∈ S, d v) ≠ 0 := by
    simpa only [d,sum_add_distrib,sum_ite_eq,if_neg hr,add_zero] using
      (ha ⟨S,hs,hr⟩ (mem_filter.mpr ⟨mem_univ _,hc⟩) (subset_univ S))
  refine ⟨d,hd,fun S hs ht hc => ?_⟩
  by_cases hr : r ∈ S
  · intro he
    rw [← sum_add_sum_compl S,he,zero_add] at hd
    exact hside Sᶜ ht (by simpa) (by rwa [cutWeight_compl hx.symm]) hd
  exact hside S hs hr hc

#print axioms light_cut_labels

end
end RailBridge.Transport
