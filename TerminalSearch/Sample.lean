import TerminalSearch.Charges
import TerminalSearch.CutRates
import TerminalSearch.Transport

/-!
# A parity sample with a cost for each small cut

The graph can have bridges and more than one component.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical symmDiff
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] {g : E → V × V}

/-- A bridge can lose both units of frequency. Only a two-edge cut
with an edge of rate one can cause any other loss. -/
private theorem physical_limit (v : J → V) (M : J → Finset E)
    (A : Finset E) (b a : E ⊕ J → ℕ)
    (hb : b = Sum.elim (fun e => if e ∈ A then 1 else 2) (fun _ => 2))
    (h0 : ∀ e, a e = 0 → ∃ f, cutSupport (manySplit g v M) f = {e})
    (h1 : ∀ e, a e < b e → 0 < a e → ∃ d f, d ≠ e ∧ b d = 1 ∧
      cutSupport (manySplit g v M) f = {e,d}) (e : E) :
    2 ≤ a (.inl e) + (if e ∈ A then 1 else 0) + edgeLoss g e := by
  subst b
  by_cases hz : a (.inl e) = 0
  · obtain ⟨f,hf⟩ := h0 _ hz
    have hcut : cutSupport g (fun x => f (.inl x)) = {e} :=
      lift_no_connector v M f {e} (by simpa only [image_singleton] using hf)
    have hz' : edgeLoss g e = 2 := if_pos ⟨_,hcut⟩
    rw [hz']
    omega
  by_cases h : e ∈ A
  · rw [if_pos h]
    omega
  rw [if_neg h]
  by_cases h2 : 2 ≤ a (.inl e)
  · omega
  obtain ⟨d,f,hd,hd',hf⟩ := h1 (.inl e) (by simp [h]; omega) (Nat.pos_of_ne_zero hz)
  rcases d with d | j
  · have hne : e ≠ d := fun h => hd (congrArg Sum.inl h.symm)
    have hcut : cutSupport g (fun x => f (.inl x)) = {e,d} :=
      lift_no_connector v M f {e,d} (by simpa only [image_insert, image_singleton] using hf)
    have hex : ∃ z, e ∈ cutSupport g z ∧ boundary g z = 2 :=
      ⟨_,by rw [hcut]; simp, by rw [←cutSupport_card, hcut, card_pair hne]⟩
    unfold edgeLoss
    rw [if_pos hex]
    split <;> omega
  · simp at hd'

private theorem connector_limit (hl : ∀ e, (g e).1 ≠ (g e).2)
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j))
    (b a : E ⊕ J → ℕ) (hb : ∀ j, b (.inr j) = 2)
    (h0 : ∀ e, a e = 0 → ∃ f, cutSupport (manySplit g v M) f = {e})
    (h1 : ∀ e, a e < b e → 0 < a e → ∃ d f, d ≠ e ∧ b d = 1 ∧
      cutSupport (manySplit g v M) f = {e,d}) (j : J) :
    2 ≤ a (.inr j) + pairLoss g (v j) := by
  by_cases hz : a (.inr j) = 0
  · obtain ⟨f,hf⟩ := h0 _ hz
    have hcut : cutSupport g (fun x => f (.inl x)) = M j := by
      have h := lift_one_connector hl v M hm hd f ∅ j (by simpa using hf)
      have hsym : (∅ : Finset E) ∆ M j = M j := by ext a; simp [mem_symmDiff]
      exact h.trans hsym
    have hex : ∃ z, cutSupport g z ⊆ star g (v j) ∧ boundary g z = 2 :=
      ⟨_, by rw [hcut]; exact (hm j).1, by rw [←cutSupport_card,hcut,(hm j).2]⟩
    rw [pairLoss,if_pos hex]
    omega
  by_cases h2 : 2 ≤ a (.inr j)
  · omega
  obtain ⟨d,f,_,hd',hf⟩ := h1 (.inr j) (by rw [hb]; omega) (Nat.pos_of_ne_zero hz)
  rcases d with e | k
  · have hcut : cutSupport g (fun x => f (.inl x)) = {e} ∆ M j :=
      lift_one_connector hl v M hm hd f {e} j (by simpa only [image_singleton] using hf)
    have hex : ∃ z D, D ⊆ star g (v j) ∧ D.card = 2 ∧ (cutSupport g z ∆ D).card = 1 :=
      ⟨_, M j, (hm j).1, (hm j).2, by rw [hcut,symmDiff_symmDiff_cancel_right,card_singleton]⟩
    unfold pairLoss
    rw [if_pos hex]
    split <;> omega
  · rw [hb] at hd'
    omega

/-- Select an even set. One extra doubled edge pays for each missed pair. -/
theorem terminal_sample (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (I : Finset V) (hi : ∀ j, v j ∈ I) (hv : Function.Injective v)
    (A R : Finset E) (hM : ∀ j, M j ⊆ A) (hR : R ⊆ A) :
    ∃ Z : Finset E, EvenState g Z ∧
      3 * (Zᶜ.card + 2 * (R ∩ Z).card +
        2 * (univ.filter fun j => ¬ (Zᶜ ∩ M j).Nonempty).card) ≤
        Fintype.card E + A.card + 2 * R.card + cutLoss g I := by
  have hd : ∀ i j, i ≠ j → v i = v j → Disjoint (M i) (M j) :=
    fun _ _ hn h => (hn (hv h)).elim
  let H := manySplit g v M
  let b : E ⊕ J → ℕ := Sum.elim (fun e => if e ∈ A then 1 else 2) fun _ => 2
  have hb : ∀ e, b e = 1 ∨ b e = 2 := by
    rintro (e|j)
    · by_cases he : e ∈ A <;> simp [b,he]
    · exact Or.inr rfl
  obtain ⟨a,ha,hcut,h0,h1⟩ := complete_rates H b hb
  have hle (e) : 3 * a e ≤ 2 * 3 := by
    have := ha e
    specialize hb e
    omega
  obtain ⟨q,hq,D,hD,hfreq⟩ := parity_rates (manySplit_loopless hl v M) 3 (by decide) a hle hcut
  let Y i := univ.filter fun e => Sum.inl e ∈ D i
  refine sample_with_repairs hq v M (fun j => (hm j).2) I hi hv A R hM hR Y
    (fun i => manySplit_project_edges (D i) v M (hD i)) (fun e => a (.inl e)) ?_ ?_
    (physical_limit v M A b a rfl h0 h1) ?_
  · intro e
    simpa only [Y,mem_filter,mem_univ,true_and] using hfreq (.inl e)
  · intro e he
    simpa [b,he] using ha (.inl e)
  intro j
  have heq : (∑ k, if Odd (Y k ∩ M j).card then 1 else 0) = q * a (.inr j) := by
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (hfreq (.inr j))
    exact if_congr (manySplit_project_pair (D i) hl v M (fun j => (hm j).1) hd (hD i) j).symm
      rfl rfl
  rw [heq,←mul_add,mul_comm 2]
  exact Nat.mul_le_mul_left q (connector_limit hl v M hm hd b a (fun _ => rfl) h0 h1 j)

#print axioms terminal_sample

end
end RailBridge.Paired
