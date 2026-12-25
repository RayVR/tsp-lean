import QuotaExtension

/-!
# A test for one prescribed port quota

One insertion is equivalent to equality of the quota at the chosen label.
Contraction keeps the number of rows. Extension can use two copies.
-/

namespace RailBridge.Subdivision.Insertion

open Finset Equiv LineCore

variable {I : Type} [Fintype I] [DecidableEq I] (r : I) {R : Perm (I × Bool)}
    {M k : ℕ} {f : Fin (3*k) → I × Bool → ℕ}

private theorem extra_bound (ht : portTotal R f r = 2*k)
    (q : (I ⊕ Bool) × Bool) (hq : ∀ p, q ≠ ports r (.inl (some p))) :
    (∑ j, (extendRow r R (f j) false q + extendRow r R (f j) true q)) ≤ 2*(2*k) := by
  have elem (j) : extendRow r R (f j) false q + extendRow r R (f j) true q ≤
      if q = ports r (.inr 1) then 2 * portBit R (f j) (r,false)
      else 2 - portBit R (f j) (r,false) := by
    obtain ⟨o,rfl⟩ := (ports r).surjective q
    rcases o with (_|p)|i
    · rw [extend_new,extend_new]
      simp only [EmbeddingLike.apply_eq_iff_eq,reduceCtorEq,↓reduceIte,portBit]
      omega
    · exact (hq p rfl).elim
    rw [extend_triangle,extend_triangle]
    fin_cases i <;> simp [portBit] <;> omega
  apply (sum_le_sum (fun j _ => elem j)).trans
  unfold portTotal at ht
  by_cases he : q = ports r (.inr 1)
  · simp [he,← mul_sum,ht]
  simp only [if_neg he]
  have hu : (∑ j, (2 - portBit R (f j) (r,false))) + (∑ j, portBit R (f j) (r,false)) =
      ∑ _ : Fin (3*k), 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by unfold portBit; omega
  rw [ht] at hu
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hu
  omega

/-- Two copies suffice with the same multiplicity bound in each row.
All original odd-incidence frequencies remain unchanged. -/
theorem extend_rows (hR : ∀ p, p.1 ≠ (R p).1) (hM : 1 ≤ M)
    (h : SplitRows R M f) (ht : portTotal R f r = 2*k) :
    ∃ g : Fin (3*(2*k)) → (I ⊕ Bool) × Bool → ℕ, SplitRows (rotation r R) M g ∧
      ∀ i, portTotal (rotation r R) g (.inl i) = 2 * portTotal R f i := by
  let e : Fin (3*(2*k)) ≃ Fin (3*k) × Bool := Fintype.equivOfCardEq (by simp; omega)
  let g (j : Fin (3*(2*k))) := extendRow r R (f (e j).1) (e j).2
  have hs (d : Fin (3*k) → Bool → ℕ) :
      (∑ j, d (e j).1 (e j).2) = ∑ j, (d j false + d j true) := by
    rw [e.sum_comp (fun p => d p.1 p.2),Fintype.sum_prod_type]
    simp [add_comm]
  have keep (i : I) :
      portTotal (rotation r R) g (.inl i) = 2 * portTotal R f i := by
    unfold portTotal g
    rw [hs (fun j b => portBit (rotation r R) (extendRow r R (f j) b) (.inl i,false))]
    simp only [extend_original,sum_add_distrib,two_mul]
  refine ⟨g,⟨fun j => extend_even r R _ _ hR (h.1 _),?_,
    fun j => extend_connected r R _ _ (h.2.2.1 _),
    fun j => extend_bound r R _ _ hM (h.2.2.2.1 _),?_⟩,keep⟩
  · intro i
    rw [← portTotal_eq (loopless r hR)]
    cases i with
    | inl i =>
      rw [keep]
      exact Nat.mul_le_mul_left 2 (h.quota hR i)
    | inr a =>
      have hu : portTotal (rotation r R) g (.inr a) + portTotal R f r =
          ∑ _ : Fin (3*k), 2 := by
        unfold portTotal g
        rw [hs (fun j b => portBit (rotation r R) (extendRow r R (f j) b) (.inr a,false)),
          ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [extend_first,extend_first]
        cases a <;> simp [portBit] <;> omega
      rw [ht] at hu
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hu
      omega
  intro q
  unfold g
  rw [hs (fun j b => extendRow r R (f j) b q)]
  by_cases he : ∃ p, q = ports r (.inl (some p))
  · obtain ⟨p,rfl⟩ := he
    simp only [extend_old,sum_add_distrib]
    have := h.2.2.2.2 p
    omega
  exact extra_bound r ht q (not_exists.mp he)

/-- One specified port equality is equivalent to the ordinary quotas
on the rotation with an extra triangle. -/
theorem split_iff_exact (hR : ∀ p, p.1 ≠ (R p).1) (hM : 1 ≤ M) :
    (∃ k, 0 < k ∧ ∃ g : Fin (3*k) → (I ⊕ Bool) × Bool → ℕ,
      SplitRows (rotation r R) M g) ↔
    ∃ k, 0 < k ∧ ∃ f : Fin (3*k) → I × Bool → ℕ, SplitRows R M f ∧
      portTotal R f r = 2*k := by
  constructor
  · rintro ⟨k,hk,g,hg⟩
    obtain ⟨f,hf,ht,_⟩ := contract_rows r hR hg
    exact ⟨k,hk,f,hf,ht⟩
  rintro ⟨k,hk,f,hf,ht⟩
  obtain ⟨g,hg,_⟩ := extend_rows r hR hM hf ht
  exact ⟨2*k,by omega,g,hg⟩

#print axioms extend_rows
#print axioms split_iff_exact

end RailBridge.Subdivision.Insertion
