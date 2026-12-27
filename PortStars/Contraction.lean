import PortStars.Substitution

/-!
# Capacities on the links after contraction

Contraction cannot increase the number of components of a row.
A budget on the full graph therefore restricts to the original
capacities on the links. The blocks need no internal tests.
-/

namespace RailBridge.CycleMixture
open Finset Paired Uniform PairRank SixBlock
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}

omit [Fintype V] [DecidableEq V] [Fintype I] in
theorem project_even (l : V → I) {X : Finset E} (h : EvenState g X) :
    EvenState (linkGraph g l) (X.subtype (· ∈ changes g l)) := by
  intro f
  let w e := f (l (g e).1) + f (l (g e).2)
  refine (link_sum g l X w).trans ?_
  refine (sum_subset (s₁ := X ∩ changes g l) (s₂ := X) inter_subset_left ?_).trans (h (f ∘ l))
  intro e he hn
  have hh : l (g e).1 = l (g e).2 := Classical.byContradiction fun hh =>
    hn (mem_inter.mpr ⟨he,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
  simp [w,hh,zmod_two_double]

omit [DecidableEq V] in
private theorem rank_contraction [Nonempty V] (hc : Connected g univ)
    (hl : Function.Surjective l) (X P : Finset E) :
    repairRank (Prod.map l l ∘ g) X P ≤ repairRank g X P := by
  letI : Nonempty I := Nonempty.map l inferInstance
  obtain ⟨f,hf,he⟩ := repair_rank_labels (quotient_connected hl hc) X P
  have hh := labels_le_repair_rank hc (s := X) (P := P) (f ∘ l) hf
  rw [← image_image,image_univ_of_surjective hl,he] at hh
  exact hh

theorem excess_contraction [Nonempty V] (hc : Connected g univ)
    (hl : Function.Surjective l) (X P : Finset E) :
    pairExcess (Prod.map l l ∘ g) Pᶜ X ≤ pairExcess g Pᶜ X := by
  letI : Nonempty I := Nonempty.map l inferInstance
  have hq := quotient_connected hl hc
  simp only [pairExcess,parts_repair hq,parts_repair hc]
  have h₁ : (repairRank (Prod.map l l ∘ g) X P : ℝ) ≤ repairRank g X P :=
    by exact_mod_cast rank_contraction hc hl X P
  have h₂ : (repairRank (Prod.map l l ∘ g) (univ \ X) P : ℝ) ≤ repairRank g (univ \ X) P :=
    by exact_mod_cast rank_contraction hc hl (univ \ X) P
  push_cast
  linarith

/-- The bound on each link survives contraction, even if the blocks are disconnected. -/
theorem PairBudget.contract [Nonempty V] {b : E → ℝ}
    (h : PairBudget g b) (hc : Connected g univ) (hl : Function.Surjective l) :
    PairBudget (linkGraph g l) (fun e => b e.val) := by
  obtain ⟨K,_,p,X,hp,ht,he,hb⟩ := h
  refine ⟨K,inferInstance,p,fun i => (X i).subtype (· ∈ changes g l),hp,ht,
    fun i => project_even l (he i),fun D => ?_⟩
  let P := (univ \ D).image (fun e : ↥(changes g l) => e.val)
  have hD : (Pᶜ).subtype (· ∈ changes g l) = D := by
    ext e
    rw [mem_subtype,mem_compl]
    have hh : e.val ∈ P ↔ e ∈ univ \ D := by
      unfold P
      rw [mem_image]
      exact ⟨fun ⟨z,hz,h⟩ => Subtype.ext h ▸ hz,fun h => ⟨_,h,rfl⟩⟩
    simp [hh]
  have hP := hb Pᶜ
  rw [show univ \ Pᶜ = P by ext; simp] at hP
  have hsum : ∑ e ∈ P, b e = ∑ e ∈ univ \ D, b e.val := sum_image Subtype.val_injective.injOn
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i))
    (hP.trans_eq hsum)
  have heq := excess_contraction hc hl (X i) P
  rw [link_excess,hD] at heq
  exact heq

#print axioms PairBudget.contract

end
end RailBridge.CycleMixture
