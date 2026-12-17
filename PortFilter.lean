import TreeAddresses

namespace TourDecomposition
open Finset SelectedCutTours TSPRealTours

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Select endpoint pairs by their sizes and total charges. -/
def portFilter (a : V → ℕ) (H : ℕ) (D : ℕ → ℕ → Finset V)
    (L K b : ℕ) (z : V) : Finset (Finset V × Finset V) :=
  (univ.powerset ×ˢ univ.powerset).filter fun p =>
    p.1.card = p.2.card ∧ p.1.card ≤ K + b ∧
      ∑ x ∈ p.1, charge a H D L z x ≤ (H + L) * b ∧
      ∑ x ∈ p.2, charge a H D L z x ≤ (H + L) * b

/-- Test one endpoint pair without the semantic powerset pool. -/
def passesPorts (a : V → ℕ) (H : ℕ) (D : ℕ → ℕ → Finset V)
    (L K b : ℕ) (z : V) (p : Finset V × Finset V) : Bool :=
  decide (p.1.card = p.2.card ∧ p.1.card ≤ K + b ∧
    ∑ x ∈ p.1, charge a H D L z x ≤ (H + L) * b ∧
    ∑ x ∈ p.2, charge a H D L z x ≤ (H + L) * b)

theorem mem_portFilter {a : V → ℕ} {H : ℕ} {D : ℕ → ℕ → Finset V}
    {L K b : ℕ} {z : V} {p : Finset V × Finset V} :
    p ∈ portFilter a H D L K b z ↔
      p.1.card = p.2.card ∧ p.1.card ≤ K + b ∧
        ∑ x ∈ p.1, charge a H D L z x ≤ (H + L) * b ∧
        ∑ x ∈ p.2, charge a H D L z x ≤ (H + L) * b := by
  simp [portFilter]

theorem passesPorts_eq_true_iff {a : V → ℕ} {H : ℕ} {D : ℕ → ℕ → Finset V}
    {L K b : ℕ} {z : V} {p : Finset V × Finset V} :
    passesPorts a H D L K b z p = true ↔ p ∈ portFilter a H D L K b z := by
  simp [passesPorts,mem_portFilter]

/-- The candidate sets examined by the charge test have this limit. -/
def chargeVisitBound (H K : ℕ) : ℕ := H * (H * (2^H * K))

omit [Fintype V] in
theorem charge_candidates_bound (a : V → ℕ) (H : ℕ) (D : ℕ → ℕ → Finset V)
    {K : ℕ} (hK : ∀ d j, (D d j).card ≤ K) (z : V) :
    ∑ q ∈ range H, (candidates a H D z q).card ≤ chargeVisitBound H K := by
  calc
    _ ≤ ∑ _q ∈ range H, H * (2^H * K) := by
      apply sum_le_sum
      intro q hq
      refine (candidate_bound a H D hK z q).trans (Nat.mul_le_mul_left H ?_)
      exact Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by omega) (by
        have := mem_range.mp hq
        omega))
    _ = _ := by simp [chargeVisitBound]

omit [Fintype V] [DecidableEq V] in
theorem charge_list_visits_bound (a : V → ℕ) (H : ℕ) (D : ℕ → ℕ → Finset V)
    {K : ℕ} (hK : ∀ d j, (D d j).card ≤ K) (z : V) :
    ∑ q ∈ range H, ∑ p ∈ range H, ∑ j ∈ range (2^(q+1)),
      (D (p+q+1) (2^(q+1) * block a H p z + j)).card ≤ chargeVisitBound H K := by
  calc
    _ ≤ ∑ q ∈ range H, ∑ _p ∈ range H, ∑ _j ∈ range (2^(q+1)), K := by
      exact sum_le_sum (fun q _ => sum_le_sum (fun p _ => sum_le_sum (fun j _ => hK _ _)))
    _ ≤ ∑ _q ∈ range H, H * (2^H * K) := by
      apply sum_le_sum
      intro q hq
      simp only [sum_const,card_range,smul_eq_mul]
      exact Nat.mul_le_mul_left H (Nat.mul_le_mul_right K
        (Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hq; omega)))
    _ = _ := by simp [chargeVisitBound]

omit [Fintype V] in
private theorem image_equiv {s : Finset V} {w : ℕ} (f : Fin w ≃ ↑s) :
    univ.image (fun i => (f i).val) = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (f i).property
  · intro hx
    refine mem_image.mpr ⟨f.symm ⟨x,hx⟩,mem_univ _,?_⟩
    simp

/-- Each accepted pair has a key representation. -/
theorem portFilter_subset_namePairs (a : V → ℕ) (H : ℕ) (D : ℕ → ℕ → Finset V)
    (L K b : ℕ) (z : V) :
    portFilter a H D L K b z ⊆ namePairs a H D L K b z := by
  intro p hp
  obtain ⟨hcard,hwidth,hsum₁,hsum₂⟩ := mem_portFilter.mp hp
  let w := p.1.card
  let f : Fin w ≃ ↑p.1 :=
    (Fintype.equivFinOfCardEq (by simp [w])).symm
  have hcard₂ : Fintype.card ↑p.2 = w := by
    simpa [w] using hcard.symm
  let g : Fin w ≃ ↑p.2 := (Fintype.equivFinOfCardEq hcard₂).symm
  let q : Σ w : ℕ, (Fin w → V) × (Fin w → V) :=
    ⟨w, fun i => (f i).val, fun i => (g i).val⟩
  have hf : ∑ i, charge a H D L z (f i).val = ∑ x ∈ p.1, charge a H D L z x := by
    rw [Equiv.sum_comp f (fun x => charge a H D L z x.val), univ_eq_attach, sum_attach]
  have hg : ∑ i, charge a H D L z (g i).val = ∑ x ∈ p.2, charge a H D L z x := by
    rw [Equiv.sum_comp g (fun x => charge a H D L z x.val), univ_eq_attach, sum_attach]
  unfold namePairs
  refine mem_image.mpr ⟨q,?_,?_⟩
  · unfold keys
    refine mem_sigma.mpr ⟨mem_range.mpr (by change p.1.card < K + b + 1; omega),?_⟩
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hf.trans_le hsum₁⟩,
      mem_filter.mpr ⟨mem_univ _,hg.trans_le hsum₂⟩⟩
  · exact Prod.ext (image_equiv f) (image_equiv g)

/-- A key pair of equal size satisfies the finite filter. -/
theorem namePairs_mem_portFilter (a : V → ℕ) (H : ℕ) (D : ℕ → ℕ → Finset V)
    (L K b : ℕ) (z : V) {p : Finset V × Finset V}
    (hp : p ∈ namePairs a H D L K b z) (hcard : p.1.card = p.2.card) :
    p ∈ portFilter a H D L K b z := by
  obtain ⟨⟨w,u,v⟩,hkey,rfl⟩ := mem_image.mp hp
  obtain ⟨hw,huv⟩ := mem_sigma.mp hkey
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  have hw' : w ∈ range (K + b + 1) := by simpa using hw
  have hsum₁ := (mem_filter.mp hu).2
  have hsum₂ := (mem_filter.mp hv).2
  have hwidth : (univ : Finset (Fin w)).card ≤ K + b := by
    simpa using Nat.le_of_lt_succ (mem_range.mp hw')
  rw [mem_portFilter]
  refine ⟨hcard,card_image_le.trans hwidth,?_,?_⟩
  · exact (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans hsum₁
  · exact (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans hsum₂

/-- The finite test is equivalent to a key representation of equal size. -/
theorem mem_portFilter_iff_namePairs (a : V → ℕ) (H : ℕ)
    (D : ℕ → ℕ → Finset V) (L K b : ℕ) (z : V) (p : Finset V × Finset V) :
    p ∈ portFilter a H D L K b z ↔
      p ∈ namePairs a H D L K b z ∧ p.1.card = p.2.card := by
  constructor
  · intro hp
    exact ⟨portFilter_subset_namePairs a H D L K b z hp,(mem_portFilter.mp hp).1⟩
  · rintro ⟨hp,hcard⟩
    exact namePairs_mem_portFilter a H D L K b z hp hcard

omit [Fintype V] in
/-- The two prefix rows have the same number of names. -/
theorem prefix_name_cards (a : V → ℕ) (H : ℕ) (D : ℕ → ℕ → Finset V)
    (z r : V) (l : List V) (ht : IsTour r l) (d : ℕ) :
    ((entries (side a H z true d) r l).image (arcName a H D)).card =
      ((entries (side a H z false d) r l).image (arcName a H D)).card := by
  rw [card_image_iff.mpr (names_injective a H D _ ht),
    card_image_iff.mpr (names_injective a H D _ ht)]
  exact opposite_sizes a H z r l ht d

/-- All represented prefix pairs satisfy the finite filter. -/
theorem prefix_pair_mem_portFilter (a : V → ℕ) (H : ℕ)
    (D : ℕ → ℕ → Finset V) (L K b : ℕ) (z r : V) (l : List V)
    (ht : IsTour r l) (d : ℕ)
    (hp : ((entries (side a H z true d) r l).image (arcName a H D),
      (entries (side a H z false d) r l).image (arcName a H D)) ∈
        namePairs a H D L K b z) :
    ((entries (side a H z true d) r l).image (arcName a H D),
      (entries (side a H z false d) r l).image (arcName a H D)) ∈
        portFilter a H D L K b z :=
  namePairs_mem_portFilter a H D L K b z hp (prefix_name_cards a H D z r l ht d)

#print axioms portFilter_subset_namePairs
#print axioms passesPorts_eq_true_iff
#print axioms charge_candidates_bound
#print axioms charge_list_visits_bound
#print axioms namePairs_mem_portFilter
#print axioms mem_portFilter_iff_namePairs
#print axioms prefix_name_cards
#print axioms prefix_pair_mem_portFilter

end TourDecomposition
