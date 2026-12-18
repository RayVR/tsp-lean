import CountedCenters
import UnitProjection
import ConnectedLayers

/-!
# Three permutation classes for a unit tensor

A perfect matching assigns one head to each center. The other heads give a second permutation.
The relative permutation gives the third class of edges.
-/

namespace FractionalCuts
open Finset TourCertificate
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem head_permutations (f g : V → V)
    (hd : ∀ i, i ≠ f i ∧ i ≠ g i ∧ f i ≠ g i)
    (hdegree : ∀ v, (Finset.univ.filter fun i => f i = v).card +
      (Finset.univ.filter fun i => g i = v).card = 2) :
    ∃ F G : Equiv.Perm V,
      ∀ i, (F i = f i ∧ G i = g i) ∨ (F i = g i ∧ G i = f i) := by
  let R (i : V) : Finset V := {f i, g i}
  let rel (i v : V) : Prop := v = f i ∨ v = g i
  have hright (v : V) :
      (Finset.bipartiteBelow rel (Finset.univ : Finset V) v).card = 2 := by
    have heq : (Finset.bipartiteBelow rel (Finset.univ : Finset V) v) =
        (Finset.univ.filter fun i => f i = v) ∪
          (Finset.univ.filter fun i => g i = v) := by
      ext i
      simp [Finset.bipartiteBelow, rel, eq_comm]
    have hdis : Disjoint (Finset.univ.filter fun i => f i = v)
        (Finset.univ.filter fun i => g i = v) := by
      rw [Finset.disjoint_left]
      intro i hif hig
      exact (hd i).2.2 ((Finset.mem_filter.mp hif).2.trans (Finset.mem_filter.mp hig).2.symm)
    rw [heq, Finset.card_union_of_disjoint hdis, hdegree]
  have hall (A : Finset V) : A.card ≤ (A.biUnion R).card := by
    suffices hmul : A.card * 2 ≤ (A.biUnion R).card * 2 by omega
    refine Finset.card_mul_le_card_mul rel (fun i hi => ?_) (fun v hv => ?_)
    · have hpair : ({f i, g i} : Finset V).card = 2 := by simp [(hd i).2.2]
      rw [← hpair]
      apply Finset.card_le_card
      intro v hv'
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_biUnion.mpr ⟨i, hi, by simpa [R] using hv'⟩
      · simpa [rel] using hv'
    · rw [← hright v]
      apply Finset.card_le_card
      intro i hi'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2⟩
  obtain ⟨p, hp_inj, hp⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective R).mp hall
  have hp_mem (i : V) : p i = f i ∨ p i = g i := by
    simpa [R] using hp i
  have hp_bij : Function.Bijective p :=
    (Fintype.bijective_iff_injective_and_card p).mpr ⟨hp_inj, rfl⟩
  let F : Equiv.Perm V := Equiv.ofBijective p hp_bij
  let other (i : V) : V := if p i = f i then g i else f i
  have hswap (i : V) :
      (F i = f i ∧ other i = g i) ∨ (F i = g i ∧ other i = f i) := by
    rcases hp_mem i with hpf | hpg
    · exact Or.inl ⟨hpf, by simp [other, hpf]⟩
    · have hne : p i ≠ f i := by
        intro h
        exact (hd i).2.2 (h.symm.trans hpg)
      exact Or.inr ⟨hpg, by simp [other, hne]⟩
  have hterm (i v : V) :
      (if f i = v then 1 else 0) + (if g i = v then 1 else 0) =
        (if F i = v then 1 else 0) + (if other i = v then 1 else 0) := by
    rcases hswap i with h | h <;> simp [h.1, h.2, Nat.add_comm]
  have hother_surj : Function.Surjective other := by
    intro v
    have hsum := sum_congr (s₁ := univ) rfl (fun i _ => hterm i v)
    simp only [sum_add_distrib,sum_boole,Nat.cast_id,hdegree] at hsum
    have hFcard : (univ.filter fun i => F i = v).card = 1 := by
      rw [card_filter,Equiv.sum_comp F (fun x => if x = v then (1:ℕ) else 0)]
      simp
    obtain ⟨i,hi⟩ := card_pos.mp
      (show 0 < (univ.filter fun i => other i = v).card by omega)
    exact ⟨i,(mem_filter.mp hi).2⟩
  have hother_bij : Function.Bijective other :=
    (Fintype.bijective_iff_surjective_and_card other).mpr ⟨hother_surj, rfl⟩
  let G : Equiv.Perm V := Equiv.ofBijective other hother_bij
  exact ⟨F, G, fun i => hswap i⟩

private theorem sum_edgeUse_perm (P : Equiv.Perm V) (i j : V) :
    ∑ k, edgeUse i j k (P k) = permEdge P i j := by
  simp [edgeUse,permEdge,ite_and,sum_add_distrib]

/-- A unit integer triple tensor has three permutation edge classes. -/
theorem TripleCounts.permutation_centers {m : V → V → V → ℕ}
    (hm : TripleCounts 1 m) :
    ∃ (h : V ≃ CountedCopy m) (F G : Equiv.Perm V),
      (∀ i, copyTriple (h i) = {i,F i,G i}) ∧
      (∀ i, i ≠ F i ∧ i ≠ G i ∧ F i ≠ G i) ∧
      (∀ i j, (∑ l, m i j l) =
        permEdge F i j + permEdge G i j + permEdge (F.symm.trans G) i j) ∧
      (∀ r (S : Finset V), S.Nonempty → S ⊂ univ.erase r →
        ∃ i ∈ S, (F i ∉ S ∧ F i ≠ r) ∨ (G i ∉ S ∧ G i ≠ r)) := by
  obtain ⟨h,f,g,hrow,hd,hheads,hdelete₀⟩ :=
    unit_anchor (copyTriple (m := m)) (fun i => i.1.property)
      (by simpa using counted_degree hm) (by simpa using counted_sparse hm)
  obtain ⟨F, G, hswap⟩ := head_permutations f g hd hheads
  have hrow' (i : V) : copyTriple (h i) = {i, F i, G i} := by
    rw [hrow]
    rcases hswap i with hs | hs
    · simp [hs.1, hs.2]
    · simp [hs.1, hs.2, Finset.pair_comm]
  have hd' (i : V) : i ≠ F i ∧ i ≠ G i ∧ F i ≠ G i := by
    rcases hswap i with hs | hs
    · simpa [hs.1, hs.2] using hd i
    · exact ⟨by simpa [hs.1] using (hd i).2.1,
        by simpa [hs.2] using (hd i).1,
        by simpa [hs.1, hs.2] using (hd i).2.2.symm⟩
  have hdelete : ∀ r (S : Finset V), S.Nonempty → S ⊂ Finset.univ.erase r →
      ∃ i, i ∈ S ∧ ((F i ∉ S ∧ F i ≠ r) ∨ (G i ∉ S ∧ G i ≠ r)) := by
    intro r S hS hSp
    obtain ⟨i,hi,hout'⟩ := hdelete₀ r S hS hSp
    refine ⟨i,hi,?_⟩
    rcases hswap i with hfg | hgf
    · simpa [hfg.1, hfg.2] using hout'
    · simpa [hgf.1, hgf.2, or_comm] using hout'
  refine ⟨h, F, G, hrow', hd', ?_, hdelete⟩
  intro i j
  by_cases hij : i = j
  · subst j
    have hl (l) : m i i l = 0 := by rw [hm.arms,hm.centers,hm.diag]
    have hrel : G (F.symm i) ≠ i := by
      simpa using (hd' (F.symm i)).2.2.symm
    simp [hl,permEdge,(hd' i).1.symm,(hd' i).2.1.symm,hrel]
  rw [← counted_pair hm hij,card_filter,
    ← h.sum_comp (fun e => if i ∈ copyTriple e ∧ j ∈ copyTriple e then (1:ℕ) else 0)]
  have hpoint (k : V) :
      (if i ∈ copyTriple (h k) ∧ j ∈ copyTriple (h k) then 1 else 0) =
        TourCertificate.edgeUse i j k (F k) +
          TourCertificate.edgeUse i j k (G k) +
          TourCertificate.edgeUse i j (F k) (G k) := by
    rw [hrow']
    apply Nat.cast_injective (R := ℝ)
    simpa [edgeUse,edgeInd] using
      (indicator_three (hd' k).1 (hd' k).2.1 (hd' k).2.2 hij).symm
  simp_rw [hpoint, Finset.sum_add_distrib]
  let H : Equiv.Perm V := F.symm.trans G
  have hcross : (∑ k, TourCertificate.edgeUse i j (F k) (G k)) =
      ∑ k, TourCertificate.edgeUse i j k (H k) := by
    calc
      (∑ k, TourCertificate.edgeUse i j (F k) (G k)) =
          ∑ k, TourCertificate.edgeUse i j (F k) (H (F k)) := by
            apply Finset.sum_congr rfl
            intro k _
            simp [H]
      _ = ∑ k, TourCertificate.edgeUse i j k (H k) :=
        Equiv.sum_comp F (fun k => TourCertificate.edgeUse i j k (H k))
  rw [hcross,sum_edgeUse_perm F,sum_edgeUse_perm G,sum_edgeUse_perm H]

#print axioms TripleCounts.permutation_centers
end
end FractionalCuts
