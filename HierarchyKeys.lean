import EndpointNames
import WeakHierarchy
import Mathlib.Data.Finset.Sigma

namespace TourDecomposition
open Finset SelectedCutTours TSPRealTours

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (a : V → ℕ) (H : ℕ) (D : ℕ → ℕ → Finset V)

/-- Two equally long rows record the endpoints of oriented paths.
Column i pairs the incoming and outgoing names of one path. -/
def keys (L K b : ℕ) (z : V) : Finset (Σ w : ℕ, (Fin w → V) × (Fin w → V)) :=
  (range (K+b+1)).sigma fun w =>
    let W := univ.filter (fun f : Fin w → V => ∑ i, charge a H D L z (f i) ≤ (H+L)*b)
    W ×ˢ W

/-- K does not change the exponent of the city count. The bound
includes all orders and all pairings of the endpoints. -/
theorem key_count {L K : ℕ} (b : ℕ) (z : V)
    (hn : Fintype.card V ≤ 2^L) (hl : 2^L ≤ 2 * Fintype.card V)
    (hH : H ≤ 3*L) (hK : ∀ d j, (D d j).card ≤ K) :
    (keys a H D L K b z).card ≤
      (K+b+1) * ((2 * Fintype.card V)^(8*b+1) *
        (24 * (K+1))^(K+b) * (K+b).factorial)^2 := by
  unfold keys
  rw [card_sigma]
  apply le_trans (sum_le_card_nsmul _ _ _ ?_) (by rw [card_range,smul_eq_mul])
  intro w hw
  have h : w ≤ K+b := Nat.le_of_lt_succ (mem_range.mp hw)
  dsimp only
  rw [card_product,← pow_two]
  apply Nat.pow_le_pow_left
  refine (polynomial_word_bound (charge a H D L z) w b H K L hl hH
    (charge_count a H D hK hn z)).trans ?_
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h))
    (Nat.factorial_le h)

omit [Fintype V] in
private theorem named_sum (ha : ∀ x, a x < 2^H) (L : ℕ)
    (z : V) (t : Bool) (r : V) (l : List V) {b d : ℕ} (hd : d ≤ H)
    (hc : ∀ i ≤ H, (clean a H D z t r l i).card ≤ b)
    {w : ℕ} (f : Fin w ≃ ↥(entries (side a H z t d) r l)) :
    ∑ i, charge a H D L z (arcName a H D (f i).val) ≤ (H+L)*b := by
  let E := entries (side a H z t d) r l
  let g := fun e => charge a H D L z (arcName a H D e)
  have he := Equiv.sum_comp f (fun e => g e.val)
  change (∑ i, g (f i).val) ≤ _
  rw [he, univ_eq_attach, sum_attach]
  exact total_charge a H D ha L z t r l hd hc

omit [Fintype V] in
theorem opposite_sizes (z : V) (r : V) (l : List V) (ht : IsTour r l) (d : ℕ) :
    (entries (side a H z true d) r l).card = (entries (side a H z false d) r l).card := by
  have h : side a H z false d = (side a H z true d)ᶜ := by
    funext v
    simp [side]
  rw [h, card_entries _ ht, card_entries _ ht]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [← closed_crossing, ← closed_crossing, crossing_compl]

/-- The key set contains all pairings for each tour with the clean bounds.
No two names in a row are equal. -/
theorem covers_pairings {K b : ℕ} (ha : ∀ x, a x < 2^H)
    (hK : ∀ i j, (D i j).card ≤ K) (L : ℕ) (z r : V) (l : List V) (ht : IsTour r l)
    {d : ℕ} (hd : d ≤ H) (hc : ∀ t i, i ≤ H → (clean a H D z t r l i).card ≤ b) :
    ∃ w : ℕ, Nonempty (Fin w ≃ ↥(entries (side a H z true d) r l)) ∧
      Nonempty (Fin w ≃ ↥(entries (side a H z false d) r l)) ∧
      ∀ (f : Fin w ≃ ↥(entries (side a H z true d) r l))
        (g : Fin w ≃ ↥(entries (side a H z false d) r l)),
        let u := fun i => arcName a H D (f i).val
        let v := fun i => arcName a H D (g i).val
        Function.Injective u ∧ Function.Injective v ∧
          (⟨w,u,v⟩ : Σ w : ℕ, (Fin w → V) × (Fin w → V)) ∈ keys a H D L K b z := by
  let w := (entries (side a H z true d) r l).card
  have he : ∀ t, Fintype.card ↥(entries (side a H z t d) r l) = w := by
    intro t
    rw [Fintype.card_coe]
    cases t
    · exact (opposite_sizes a H z r l ht d).symm
    · rfl
  refine ⟨w,⟨(Fintype.equivFinOfCardEq (he true)).symm⟩,
    ⟨(Fintype.equivFinOfCardEq (he false)).symm⟩,?_⟩
  intro f g
  have inj (t) (j : Fin w ≃ ↥(entries (side a H z t d) r l)) :
      Function.Injective (fun i => arcName a H D (j i).val) := by
    intro i k h
    apply j.injective
    exact Subtype.ext (names_injective a H D _ ht (j i).property (j k).property h)
  refine ⟨inj _ f,inj _ g,mem_sigma.mpr ⟨mem_range.mpr ?_,mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,named_sum a H D ha L z true r l hd (hc true) f⟩,
      mem_filter.mpr ⟨mem_univ _,named_sum a H D ha L z false r l hd (hc false) g⟩⟩⟩⟩
  exact Nat.lt_succ_of_le (slot_bound a H D hK z true r l ht (hc true d hd))

omit [DecidableEq V] [Fintype V] in
private theorem prefix_compatible {i j : ℕ} (hi : i ≤ H) (hj : j ≤ H)
    (p q u v x y : V)
    (hu : side a H p true i u = false) (hx : side a H p true i x = false)
    (hv : side a H p true i v = true) (hy : side a H p true i y = true) :
    side a H q true j u = side a H q true j x ∨
    side a H q true j v = side a H q true j y := by
  simp [side] at hu hx hv hy
  rcases le_total j i with h|h
  · have heq : block a H j v = block a H j y := by
      rw [← prefix_div a H h hi v, ← prefix_div a H h hi y,hv,hy]
    right
    simp [side,heq]
  · by_cases heq : block a H i p = block a H i q
    · have hout {w : V} (hw : block a H i w ≠ block a H i p) :
          block a H j w ≠ block a H j q := by
        intro he
        apply hw
        rw [heq,← prefix_div a H h hj w,← prefix_div a H h hj q,he]
      left
      simp [side,hout hu,hout hx]
    · have hout {w : V} (hw : block a H i w = block a H i p) :
          block a H j w ≠ block a H j q := by
        intro he
        apply heq
        rw [← hw,← prefix_div a H h hj w,← prefix_div a H h hj q,he]
      right
      simp [side,hout hv,hout hy]

/-- Weak exchange margins on binary prefixes give one optimum for all
the tables. Each prefix can have a different set of dirty vertices. -/
theorem weak_prefixes (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u) (r : V)
    (hg : ∀ z d, d ≤ H → ∀ u v x y,
      side a H z true d u = false → side a H z true d x = false →
      side a H z true d v = true → side a H z true d y = true →
      u ∉ D d (block a H d z) → v ∉ D d (block a H d z) →
      x ∉ D d (block a H d z) → y ∉ D d (block a H d z) →
      u ≠ x → v ≠ y → c u x + c v y ≤ c u v + c x y) :
    ∃ l, IsTour r l ∧ (∀ l', IsTour r l' → pathCost c r l r ≤ pathCost c r l' r) ∧
      ∀ z t d, d ≤ H → (clean a H D z t r l d).card ≤ 1 := by
  let F := (univ : Finset V) ×ˢ range (H+1)
  let s := fun i : V × ℕ => side a H i.1 true i.2
  let B := fun i : V × ℕ => D i.2 (block a H i.2 i.1)
  have h (i : V × ℕ) (hi : i ∈ F) : i.2 ≤ H :=
    Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hi).2)
  obtain ⟨l,ht,ho,hc⟩ := simultaneous_weak_cuts c hs s F B r
    (fun i hi j hj => prefix_compatible a H (h i hi) (h j hj) i.1 j.1)
    (fun i hi => hg i.1 i.2 (h i hi))
  refine ⟨l,ht,ho,fun z t d hd => ?_⟩
  have hk := hc (z,d) (mem_product.mpr ⟨mem_univ z, mem_range.mpr (by dsimp; omega)⟩)
  cases t
  · have hop : side a H z false d = (s (z,d))ᶜ := by funext v; simp [side,s]
    unfold clean
    rw [hop]
    exact hk.2.1
  · exact hk.1

#print axioms weak_prefixes
#print axioms key_count
#print axioms opposite_sizes
#print axioms covers_pairings

end TourDecomposition
