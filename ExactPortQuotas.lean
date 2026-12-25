import QuotaContraction
import ParityCutTours

/-!
# Exact port quotas at all labels

Insert one triangle for each label that needs equality. Each contraction
keeps the quota at all other labels. This proves a simultaneous statement
even if the number of rows can depend on the graph.
-/

namespace RailBridge.Subdivision

open Finset Equiv LineCore FractionalCuts TSPRealTours

/-- Every restriction on the multiplier that holds for all rotations
survives an exact quota at each label. -/
theorem exact_port_totals (M : ℕ) (P : ℕ → Prop)
    (h : ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (R : Perm (I × Bool)),
      (∀ p, p.1 ≠ (R p).1) →
      (∀ z : I → Bool, PathSubtour.Nonconstant z →
        4 ≤ (univ.filter fun p => z p.1 ≠ z (R p).1).card) →
      ∃ k, P k ∧ ∃ f : Fin (3*k) → I × Bool → ℕ, SplitRows R M f)
    (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (R : Perm (I × Bool))
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ z : I → Bool, PathSubtour.Nonconstant z →
      4 ≤ (univ.filter fun p => z p.1 ≠ z (R p).1).card) :
    ∃ k, P k ∧ ∃ f : Fin (3*k) → I × Bool → ℕ, SplitRows R M f ∧
      ∀ i, portTotal R f i = 2*k := by
  suffices H : ∀ n (W : Type) [Fintype W] [DecidableEq W] [Nonempty W] (A : Perm (W × Bool)),
      (∀ p, p.1 ≠ (A p).1) →
      (∀ z : W → Bool, PathSubtour.Nonconstant z →
        4 ≤ (univ.filter fun p => z p.1 ≠ z (A p).1).card) →
      ∀ S : Finset W, S.card = n →
      ∃ k, P k ∧ ∃ f : Fin (3*k) → W × Bool → ℕ, SplitRows A M f ∧
        ∀ i ∈ S, portTotal A f i = 2*k by
    obtain ⟨k,hk,f,hf,ht⟩ := H _ I R hR h4 univ rfl
    exact ⟨k,hk,f,hf,fun i => ht i (mem_univ i)⟩
  intro n
  induction n with
  | zero =>
    intro W _ _ _ A hA hcut S hs
    obtain ⟨k,hk,f,hf⟩ := h W A hA hcut
    exact ⟨k,hk,f,hf,by simp [card_eq_zero.mp hs]⟩
  | succ n ih =>
    intro W _ _ _ A hA hcut S hs
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < S.card by omega)
    let U := (S.erase r).image (Sum.inl : W → W ⊕ Bool)
    have hu : U.card = n := by
      unfold U
      rw [card_image_of_injective _ Sum.inl_injective,card_erase_of_mem hr,hs]
      rfl
    obtain ⟨k,hk,g,hg,ht⟩ := ih _ (Insertion.rotation r A) (Insertion.loopless r hA)
      (Insertion.four_cut r hA hcut) U hu
    obtain ⟨f,hf,he,hp⟩ := Insertion.contract_rows r hA hg
    refine ⟨k,hk,f,hf,fun i hi => ?_⟩
    by_cases heq : i = r
    · exact heq.symm ▸ he
    rw [hp]
    exact ht _ (mem_image_of_mem _ (mem_erase.mpr ⟨heq,hi⟩))

/-- The metric conjecture is equivalent to a common exact quota for walks.
Each edge still has an upper bound on its total count. -/
theorem half_integral_iff_exact_ports :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      (∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = (m : ℝ)) →
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x) ↔
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (R : Perm (I × Bool)),
      (∀ p, p.1 ≠ (R p).1) →
      (∀ z : I → Bool, PathSubtour.Nonconstant z →
        4 ≤ (univ.filter fun p => z p.1 ≠ z (R p).1).card) →
      ∃ k, 0 < k ∧ ∃ f : Fin (3*k) → I × Bool → ℕ, SplitRows R 2 f ∧
        ∀ i, portTotal R f i = 2*k) := by
  rw [half_integral_iff_split]
  constructor
  · exact exact_port_totals 2 (fun k => 0 < k)
  intro h I _ _ _ R hR h4
  obtain ⟨k,hk,f,hf,_⟩ := h I R hR h4
  exact ⟨k,hk,f,hf⟩

/-- The subset conjecture also permits equality at all ports simultaneously. -/
theorem parity_cut_iff_exact_ports :
    (∀ (V E : Type) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] (g : E → V × V),
      Paired.Quartic g → (∀ e, (g e).1 ≠ (g e).2) → ConnectedParityCut g) ↔
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (R : Perm (I × Bool)),
      (∀ p, p.1 ≠ (R p).1) →
      (∀ z : I → Bool, PathSubtour.Nonconstant z →
        4 ≤ (univ.filter fun p => z p.1 ≠ z (R p).1).card) →
      ∃ k, 0 < k ∧ ∃ f : Fin (3*k) → I × Bool → ℕ, SimpleSplit R f ∧
        ∀ i, portTotal R f i = 2*k) := by
  constructor
  · intro h
    apply exact_port_totals 1 (fun k => 0 < k)
    intro I _ _ _ R hR h4
    apply Doubled.simple_of_unbounded hR
    exact fun n => ⟨n+1,by omega,h _ _ _ (Doubled.quartic (by omega) hR h4)
      (Doubled.loopless hR)⟩
  intro h V E _ _ _ _ g hg hl
  obtain ⟨R,hR,h4,hc⟩ := hg.rotation_cover hl
  obtain ⟨k,hk,f,hf,_⟩ := h V R hR h4
  exact connected_parity_cut_iff.mpr ⟨k,hk,hc k (hf.cover hR)⟩

#print axioms exact_port_totals
#print axioms half_integral_iff_exact_ports
#print axioms parity_cut_iff_exact_ports

end RailBridge.Subdivision
