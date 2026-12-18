import BipartiteExpansion
import RegularGraphPoint

/-!
# A simple graph after expansion

Each port occurs on one external edge. Internal edges connect ports to centers.
Thus the graph has no parallel edges.
-/

namespace RailBridge.Join

open Finset FractionalCuts

noncomputable section

private theorem edgeInd_eq_indicator {X : Type} [DecidableEq X]
    {p q : X} (hpq : p ≠ q) (i j : X) :
    edgeInd p q i j =
      if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 1 else 0 := by
  unfold edgeInd
  by_cases h₁ : i = p ∧ j = q
  · have h₂ : ¬ (i = q ∧ j = p) := by
      rintro ⟨hi, hj⟩
      exact hpq (h₁.1.symm.trans hi)
    rw [if_pos h₁, if_neg h₂, if_pos (Or.inl h₁)]
    norm_num
  · by_cases h₂ : i = q ∧ j = p
    · rw [if_neg h₁, if_pos h₂, if_pos (Or.inr h₂)]
      norm_num
    · rw [if_neg h₁, if_neg h₂, if_neg (not_or_intro h₁ h₂)]
      norm_num

private theorem graphPoint_simple {X A : Type} [DecidableEq X] [Fintype A]
    [DecidableEq A] (k : ℕ) (d : A → X × X)
    (hloop : ∀ e, (d e).1 ≠ (d e).2)
    (hsimple : ∀ e f,
      ((d e).1 = (d f).1 ∧ (d e).2 = (d f).2) ∨
        ((d e).1 = (d f).2 ∧ (d e).2 = (d f).1) → e = f)
    (i j : X) :
    graphPoint k d i j = 0 ∨ graphPoint k d i j = 2 / (k : ℝ) := by
  let S : Finset A := univ.filter fun e ↦
    (i = (d e).1 ∧ j = (d e).2) ∨ (i = (d e).2 ∧ j = (d e).1)
  have hcard : S.card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro e f he hf
    have he' := (mem_filter.mp he).2
    have hf' := (mem_filter.mp hf).2
    rcases he' with he' | he' <;> rcases hf' with hf' | hf'
    · exact hsimple e f (Or.inl ⟨he'.1.symm.trans hf'.1, he'.2.symm.trans hf'.2⟩)
    · exact hsimple e f (Or.inr ⟨he'.1.symm.trans hf'.1, he'.2.symm.trans hf'.2⟩)
    · exact hsimple e f (Or.inr ⟨he'.2.symm.trans hf'.2, he'.1.symm.trans hf'.1⟩)
    · exact hsimple e f (Or.inl ⟨he'.2.symm.trans hf'.2, he'.1.symm.trans hf'.1⟩)
  have hsum : (∑ e, edgeInd (d e).1 (d e).2 i j) = (S.card : ℝ) := by
    simp_rw [edgeInd_eq_indicator (hloop _)]
    simp [S]
  unfold graphPoint
  rw [hsum]
  have hc : S.card = 0 ∨ S.card = 1 := by omega
  rcases hc with hc | hc <;> simp [hc]

private theorem port_edge_unique {k : ℕ} {V E : Type}
    [Fintype E] [DecidableEq E] [DecidableEq V]
    (g : E → V × V) (t : E → Fin k × Fin k)
    (hports : ∀ v (q : Fin k → ℕ),
      (∑ e, ((if (g e).1 = v then q (t e).1 else 0) +
        (if (g e).2 = v then q (t e).2 else 0))) = ∑ p, q p)
    {e f : E} {v : V} {p : Fin k}
    (he : ((g e).1 = v ∧ (t e).1 = p) ∨ ((g e).2 = v ∧ (t e).2 = p))
    (hf : ((g f).1 = v ∧ (t f).1 = p) ∨ ((g f).2 = v ∧ (t f).2 = p)) :
    e = f := by
  let q : Fin k → ℕ := fun x ↦ if x = p then 1 else 0
  let inc : E → ℕ := fun a ↦
    (if (g a).1 = v then q (t a).1 else 0) +
      (if (g a).2 = v then q (t a).2 else 0)
  have hsum : ∑ a, inc a = 1 := by
    rw [show (∑ a, inc a) = ∑ a,
        ((if (g a).1 = v then q (t a).1 else 0) +
          (if (g a).2 = v then q (t a).2 else 0)) by rfl,
      hports v q]
    simp [q]
  have hie : 1 ≤ inc e := by
    rcases he with he | he <;> simp [inc, q, he.1, he.2]
  have hif : 1 ≤ inc f := by
    rcases hf with hf | hf <;> simp [inc, q, hf.1, hf.2]
  by_contra hne
  have hpair : inc e + inc f ≤ ∑ a, inc a := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset (by simp)
  omega

theorem regular_bipartite_expansion_simple {k : ℕ} {V E : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : E → V × V) (hg : ∀ e, (g e).1 ≠ (g e).2)
    (t : E → Fin k × Fin k)
    (hports : ∀ v (q : Fin k → ℕ),
      (∑ e, ((if (g e).1 = v then q (t e).1 else 0) +
        (if (g e).2 = v then q (t e).2 else 0))) = ∑ p, q p)
    (i j : Σ _ : V, Fin (k - 1) ⊕ Fin k) :
    graphPoint k (bipartiteExpansion g t (k - 1)) i j = 0 ∨
      graphPoint k (bipartiteExpansion g t (k - 1)) i j = 2 / (k : ℝ) := by
  apply graphPoint_simple k _
  · rintro (e | ⟨v, e⟩)
    · exact fun h => hg e (congrArg Sigma.fst h)
    · simp [bipartiteExpansion, expansion, bipartiteEdges]
  · rintro (e | ⟨v, e⟩) (f | ⟨w, f⟩) hef
    · rcases hef with hef | hef
      · have hv : (g e).1 = (g f).1 := congrArg Sigma.fst hef.1
        have hp := (Sigma.ext_iff.mp hef.1).2
        rw [heq_eq_eq] at hp
        have hp' : (t e).1 = (t f).1 := by
          apply Sum.inr_injective
          simpa only [bipartiteExpansion, expansion, external] using hp
        apply congrArg Sum.inl
        apply port_edge_unique g t hports (v := (g e).1) (p := (t e).1)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inl ⟨hv.symm, hp'.symm⟩
      · have hv : (g e).1 = (g f).2 := congrArg Sigma.fst hef.1
        have hp := (Sigma.ext_iff.mp hef.1).2
        rw [heq_eq_eq] at hp
        have hp' : (t e).1 = (t f).2 := by
          apply Sum.inr_injective
          simpa only [bipartiteExpansion, expansion, external] using hp
        apply congrArg Sum.inl
        apply port_edge_unique g t hports (v := (g e).1) (p := (t e).1)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hv.symm, hp'.symm⟩
    · exfalso
      rcases hef with hef | hef
      · exact hg e ((congrArg Sigma.fst hef.1).trans
          (congrArg Sigma.fst hef.2).symm)
      · exact hg e ((congrArg Sigma.fst hef.1).trans
          (congrArg Sigma.fst hef.2).symm)
    · exfalso
      rcases hef with hef | hef
      · exact hg f ((congrArg Sigma.fst hef.1).symm.trans
          (congrArg Sigma.fst hef.2))
      · exact hg f ((congrArg Sigma.fst hef.2).symm.trans
          (congrArg Sigma.fst hef.1))
    · simp only [bipartiteExpansion, expansion, bipartiteEdges,
        Sigma.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
        Sum.inl.injEq, and_imp] at hef
      rcases hef with hef | hef
      · rcases hef with ⟨⟨hvw, h₁⟩, _, h₂⟩
        subst w
        rw [heq_eq_eq] at h₁ h₂
        have hef : e = f := by
          apply Prod.ext
          · exact Sum.inl.inj h₁
          · exact Sum.inr.inj h₂
        subst f
        rfl
      · simp at hef

#print axioms regular_bipartite_expansion_simple

end
end RailBridge.Join
