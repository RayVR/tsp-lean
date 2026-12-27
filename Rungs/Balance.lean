import Rungs.Rows
import Rungs.Peel

/-!
# One exceptional pair balances every twist pattern
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}
    {O P : Finset E}

def rows (g : E → V × V) (t : E → 𝔽) (M O P : Finset E)
    (e : E) (b : Bool) : Slot → City V × City V :=
  if e ∈ M then square (g e) (t e) (decide (e ∈ O)) (decide (e ∈ P)) b
  else single (g e) (t e) b

def Safe (g : E → V × V) (M O P : Finset E) : Prop :=
  P ⊆ O ∨ O = ∅ ∧ ∃ e ∈ M, P = {e} ∧ UniformOn g (endsOf g e)ᶜ

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem switch (e : E) (b : Bool) (f : City V → 𝔽) :
    parity f (rows g t M O P e (!b)) =
      parity f (rows g t M O P e b) + (diff f (g e).1 + diff f (g e).2) := by
  unfold rows
  split
  · exact square_switch _ _ _ _ _ _
  exact single_switch _ _ _ _

theorem pair_parity (hg : Core g) (hm : Perfect g M) (t : E → 𝔽) (O P : Finset E)
    (b : E → Bool) (q : V → 𝔽) :
    (∑ e, parity (q ∘ Prod.fst) (rows g t M O P e (b e))) = 0 := by
  have hz (v : V) : diff (q ∘ (Prod.fst : City V → V)) v = 0 := twice _
  have h := hm.cycle_parity hg q
  rw [sum_coe_sort Mᶜ (fun e => q (g e).1 + q (g e).2)] at h
  rw [← sum_add_sum_compl M, sum_eq_zero (s := M),zero_add]
  · refine Eq.trans (sum_congr rfl fun e he => ?_) h
    simp [rows,mem_compl.mp he,single_sum]
  intro e he
  simp [rows,he,square_sum,hz]

def imbalance (t : E → 𝔽) (M P : Finset E) : 𝔽 :=
  ∑ e, if e ∈ M then (if e ∈ P then 0 else 1) else t e

omit [Fintype V] [DecidableEq V] in
theorem side_parity (g : E → V × V) (t : E → 𝔽) (M O P : Finset E) (b : E → Bool) :
    (∑ e, parity Prod.snd (rows g t M O P e (b e))) = imbalance t M P := by
  unfold imbalance
  apply sum_congr rfl
  intro e _
  by_cases he : e ∈ M
  · by_cases hp : e ∈ P <;> cases b e <;> simp [rows,he,square_sum,diff,hp,twice]
  simp [rows,he,single_sum,← add_assoc,twice]

theorem balance_flip (t : E → 𝔽) {d : E} (hd : d ∈ M) (hne : imbalance t M ∅ ≠ 0) :
    imbalance t M {d} = 0 := by
  have h₁ := ((show ∀ z : 𝔽, z = 0 ∨ z = 1 by decide) _).resolve_left hne
  have he : imbalance t M ∅ = imbalance t M {d} + 1 := by
    have ht : (1 : 𝔽) = ∑ e, if e = d then 1 else 0 := by simp
    unfold imbalance
    conv_rhs => rhs; rw [ht]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases hi : e = d
    · simp [hi,hd]
    simp [hi]
  exact add_right_cancel (he.symm.trans (h₁.trans (zero_add _).symm))

theorem safe_choice (hg : Core g) (hm : Perfect g M) (v : V) (t : E → 𝔽)
    (ho : O ⊆ M) :
    ∃ P, Safe g M O P ∧ imbalance t M P = 0 := by
  by_cases h : imbalance t M ∅ = 0
  · exact ⟨∅,Or.inl (empty_subset _),h⟩
  obtain ⟨i,hi,hs⟩ : ∃ i ∈ M, Safe g M O {i} := by
    rcases O.eq_empty_or_nonempty with hO|⟨i,hi⟩
    · obtain ⟨i,hi,hs⟩ := protected_pair hm hg v
      exact ⟨i,hi,Or.inr ⟨hO,i,hi,rfl,hs⟩⟩
    exact ⟨i,ho hi,Or.inl (singleton_subset_iff.mpr hi)⟩
  refine ⟨{i},hs,?_⟩
  exact balance_flip t hi h

#print axioms safe_choice
#print axioms pair_parity
#print axioms side_parity

end
end RailBridge.Rungs
