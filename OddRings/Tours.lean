import OddRings.Expanders
import CycleMixtures.Insertion
import CycleMixtures.Lengths

/-!
# Tour bounds across the obstruction

Separate choices for the complementary pairs preserve the reserve.
A single mixed pair suffices to preserve the bound from long factors.
-/

namespace RailBridge.OddRing
open Finset Uniform
noncomputable section

open Paired PairRank CycleMixture FractionalCuts TSPRealTours

theorem road_loopless (e : Route) : (road e).1 ≠ (road e).2 := by
  rcases e with ⟨t,e⟩|⟨t,j⟩
  · have h : ∀ e, (pole e).1 ≠ (pole e).2 := by decide
    simpa [road] using h e
  simp [road,Fin.ext_iff]

variable {V E : Type} [Fintype V] [Fintype E] {g : E ⊕ Fin 3 → V × V}
    {p : Fin 3 → E ⊕ Fin 3 → Bool}

theorem reserve (ht : SixRows g p) (hm : ∀ j, PathSubtour.Nonconstant (ports p j)) :
    ∃ x, SixRows (ring g) x ∧ ∀ j i b, x j (.inr (.inl (i,b))) = p j (.inr i) := by
  obtain ⟨r,hr⟩ := passage hm
  exact ⟨_,ht.extend hr,fun _ _ _ => rfl⟩

variable [DecidableEq V] [DecidableEq E] {k : E ⊕ Fin 3 → Fin 4}

/-- Select three edges of distinct colors. The new graph has the reserve
although no proper coloring can meet the cubic minimum cut condition. -/
theorem strict (hp : Proper g k) (hw : WideTriples g k)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hk : Function.Injective (fun i => k (.inr i)))
    (u : V ⊕ Town) :
    let n := Fintype.card (V ⊕ Town)
    SubtourFeasible (graphPoint 4 (ring g)) ∧
    ∃ L : Fin n × Fin 3 × Bool → List (V ⊕ Town), (∀ i, IsTour u (L i)) ∧
      ∀ c : (V ⊕ Town) → (V ⊕ Town) → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c u (L i) u) / (6 * (n : ℝ)) ≤
        (4/3 - 2/(3 * (n : ℝ))) * objective c (graphPoint 4 (ring g)) := by
  letI : Nontrivial (V ⊕ Town) := ⟨⟨.inr (0,0),.inr (0,1),by simp only [ne_eq,Sum.inr.injEq]; decide⟩⟩
  have hg := hw.quartic hp
  have ht := Reserve.rows (hw.reserve hp (g (.inr 0)).1) hg hp
  obtain ⟨x,hx,_⟩ := reserve ht (three_colors hk)
  refine ⟨hx.feasible (extend_loopless hl road_loopless pins) (regular (hg.regular hl)),
    hx.strict ?_ ?_ u⟩
  · have hall := hp.even 0 (fun _ => 1) (by intro _ _; rfl)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at hall
    have h := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hall
    simp [Town,Site,even_iff_two_dvd]
    omega
  have he := Turns.four_count hg hl
  simp [Wire,Route,Town,Site] at he ⊢
  omega

#print axioms reserve
#print axioms strict

variable [Nonempty V] {y : E ⊕ Fin 3 → Bool}

theorem preserve {a b : ℝ} (ht : Witness g y a b)
    (hm : PathSubtour.Nonconstant (fun i => y (.inr i))) :
    ∃ x, Witness (ring g) x a b ∧ ∀ i j, x (.inr (.inl (i,j))) = y (.inr i) := by
  obtain ⟨r,hr⟩ := passage (s := ports (fun _ => y)) (fun _ => hm)
  exact ⟨_,ht.passage hr road_loopless (four ht.quartic.cuts),fun _ _ => rfl⟩

/-- The original ratio persists even though the new graph has large
shores of width six and cycles of length four. -/
theorem long_factors (r : V ⊕ Town) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {L : ℝ} (hs : ShortSides g L) (hL : 3 ≤ L)
    (hy : EvenState g (color y false)) (hm : PathSubtour.Nonconstant (fun i => y (.inr i)))
    {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t) (hmean : 1/s + 1/t ≤ 2/L)
    (h1 : ∀ A ∈ (clusters g (color y false) univ).parts, s ≤ (A.card : ℝ))
    (h2 : ∀ A ∈ (clusters g (color y true) univ).parts, t ≤ (A.card : ℝ)) :
    SubtourFeasible (graphPoint 4 (ring g)) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List (V ⊕ Town)),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : (V ⊕ Town) → (V ⊕ Town) → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (67*L-82)/(51*L-80) * objective c (graphPoint 4 (ring g)) := by
  letI : Nontrivial (V ⊕ Town) := ⟨⟨.inr (0,0),.inr (0,1),by simp only [ne_eq,Sum.inr.injEq]; decide⟩⟩
  obtain ⟨x,hx,_⟩ := preserve (length_witness hg hl hs hL hy hs0 ht0 hmean h1 h2) hm
  rw [ratio_eq hL]
  exact hx.tours r

#print axioms preserve
#print axioms long_factors

end
end RailBridge.OddRing
