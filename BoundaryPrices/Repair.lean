import BoundaryPrices.Six
import BoundaryPrices.Bits

/-!
# A bound for arbitrary cuts with shared repairs
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {u : V} {S : Finset V}
  {d : Row E} {R : Finset (Row E)}

/-- Fix one anchor per color. Parity saves one more bit if all edges of
the color remain active and there are at least two such edges. -/
def width (A X : Finset E) := A.card - if X ⊆ A ∧ 2 ≤ X.card then 2 else 1

/-- The possible traces at one color after the parity test. -/
def traceDomain (A X : Finset E) (o : E) := allowed A (if X ⊆ A then X else ∅) o

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem domain_card {A X : Finset E} {o : E} (ho : o ∈ A) :
    (traceDomain A X o).card ≤ 2 ^ width A X := by
  unfold traceDomain width
  by_cases h : X ⊆ A ∧ 2 ≤ X.card
  · rw [if_pos h.1,if_pos h]
    exact card_allowed_le_parity ho h.1 h.2
  rw [if_neg h]
  exact card_allowed_le ho

theorem trace_mem_domain {r : Row E} {A T : Finset E} {o : E} {b : Bool}
    (hu : u ∉ S) (hl : Local g u S r) (hs : Same g S r d)
    (ht : Trace g u S (r.edges b) A o T) :
    T ∈ traceDomain A (color d.x b ∩ border g S) o := by
  refine mem_allowed.mpr ⟨ht.erase_subset,?_⟩
  split
  · rename_i h
    rw [← hs.own b]
    exact ht.even_own hu (hl.1 b) subset_union_left (by rwa [hs.own b])
  · simp

/-- This bound allows the two colors to use the same crossing repair set.
It also allows the cut to contain edges at the root. -/
theorem repaired_representatives (hu : u ∉ S)
    {A : Bool → Finset E} (ha : ∀ b, active g u S (d.edges b) = A b)
    (hp : ∀ b, (A b).Nonempty)
    (hl : ∀ r ∈ R, Local g u S r ∧ Same g S r d)
    (w : E → ℝ) (C : V → (E → Bool) → ℝ) (hc : ∀ v, StarPrice (star g v) (C v)) :
    ∃ K ⊆ R, K.card ≤ 2 ^ (width (A false) (color d.x false ∩ border g S) +
        width (A true) (color d.x true ∩ border g S)) ∧
      Represents g u S d w C R (fun _ => K) := by
  classical
  choose p hpa using hp
  let X (b) := color d.x b ∩ border g S
  let D (b) := traceDomain (A b) (X b) (p b)
  let P (r : Row E) (b) := Trace g u S (r.edges b) (A b) (p b)
  have hd (b) : (D b).card ≤ 2 ^ width (A b) (X b) := domain_card (hpa b)
  have hD (r) (hr : r ∈ R) (b T) (ht : P r b T) : T ∈ D b :=
    trace_mem_domain hu (hl _ hr).1 (hl _ hr).2 ht
  obtain ⟨K,hK,hcard,hbest⟩ := exists_product_representative D (fun _ => allowed_empty _ _ _)
    (fun _ _ h _ h' => allowed_xor h h') P (fun _ _ => trace_empty)
    (fun _ _ _ _ h h' => h.xor h') (bill g S w C) R
  refine ⟨K,hK,?_,represents_of_fits hc hl ha hpa (fun _ => hK) ?_⟩
  · rw [pow_add]
    exact hcard.trans (Nat.mul_le_mul (hd false) (hd true))
  intro s _ _ r hr hf
  let Q (b) := Trace g u Sᶜ (s.edges b) (A b) (p b)
  obtain ⟨j,hj,hfit,hle⟩ := hbest Q (fun _ => trace_empty) (fun _ _ _ h h' => h.xor h')
    r hr (fun b T _ => hf b T)
  exact ⟨j,hj,fun b T ht => hfit b T (hD j (hK hj) b T ht) ht,hle⟩

#print axioms repaired_representatives

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem width_le {A X : Finset E} (hp : A.Nonempty) :
    width A X + (if 2 ≤ X.card then 2 else 1) ≤ X.card + (A \ X).card := by
  have hh := card_sdiff_add_card_inter A X
  have hA := card_pos.mpr hp
  unfold width
  by_cases hx : X ⊆ A
  · rw [inter_eq_right.mpr hx] at hh
    have hsub := card_le_card hx
    simp only [hx,true_and]
    split_ifs <;> omega
  · have hs : (A ∩ X).card < X.card := by
      apply card_lt_card
      exact ⟨inter_subset_right,fun h => hx (h.trans inter_subset_left)⟩
    rw [if_neg (fun h => hx h.1)]
    split <;> omega

omit [Fintype V] in
theorem other_ports (g : E → V × V) (S : Finset V) (u : V) (d : Row E) :
    (active g u S (d.edges false) \ (color d.x false ∩ border g S)).card +
    (active g u S (d.edges true) \ (color d.x true ∩ border g S)).card ≤
      (d.H ∩ border g S).card := by
  let O (b) := active g u S (d.edges b) \ (color d.x b ∩ border g S)
  have h (b : Bool) (e : E) (he : e ∈ O b) : e ∈ d.H ∩ border g S ∧ d.x e ≠ b := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp he
    obtain ⟨⟨he',hb⟩,_⟩ := mem_active.mp hx
    have hne : e ∉ color d.x b := fun h' => hn (mem_inter.mpr ⟨h',hb⟩)
    exact ⟨mem_inter.mpr ⟨(mem_union.mp he').resolve_left hne,hb⟩,by simpa [color] using hne⟩
  have hd : Disjoint (O false) (O true) := by
    refine disjoint_left.mpr fun e hf ht => ?_
    cases he : d.x e
    · exact (h _ _ hf).2 he
    · exact (h _ _ ht).2 he
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (fun _ h' => (h false _ h').1)
    (fun _ h' => (h true _ h').1))

omit [Fintype V] in
/-- The exponent depends on the number of cut edges and crossing repairs.
It drops by four for two mixed colors and by three for one color. -/
theorem cut_width (g : E → V × V) (S : Finset V) (u : V) (d : Row E)
    (hp : ∀ b, (active g u S (d.edges b)).Nonempty) :
    width (active g u S (d.edges false)) (color d.x false ∩ border g S) +
    width (active g u S (d.edges true)) (color d.x true ∩ border g S) ≤
    (border g S).card + (d.H ∩ border g S).card -
      ((if 2 ≤ (color d.x false ∩ border g S).card then 2 else 1) +
       (if 2 ≤ (color d.x true ∩ border g S).card then 2 else 1)) := by
  have hf := width_le (X := color d.x false ∩ border g S) (hp false)
  have ht := width_le (X := color d.x true ∩ border g S) (hp true)
  have hsum := other_ports g S u d
  have equal := color_count g S d.x false
  simp only [Bool.not_false] at equal
  omega

#print axioms cut_width

end
end RailBridge.ShorePrice
