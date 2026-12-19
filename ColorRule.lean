import ColorPairs
import LongCuts
import EightRank
import ParityConnector
import ConnectorTransport

/-!
# Connected rule from a port map

A port map gives equal weights on the six patterns of `corner 0`.
`twelve_rank` gives the partition inequalities from long cuts.
These results give a connected rule for `corner 0`.
-/

namespace CutParityLaw

open Finset

noncomputable section

/-- A regular shore is connected on the full set of internal edges. -/
theorem regular_connected {I B : Type} [Fintype B]
    {g : B → I × I} {a : Fin 4 → I}
    (hreg : RegularShore g a) :
    RailBridge.Connected g univ := by
  intro z hz i j
  by_contra hij
  have ⟨ht, hf⟩ : (∃ v, z v = true) ∧ (∃ v, (!z v) = true) := by
    cases hi : z i <;> cases hj : z j
    · exact (hij (hi.trans hj.symm)).elim
    · exact ⟨⟨j, hj⟩, ⟨i, by simp [hi]⟩⟩
    · exact ⟨⟨i, hi⟩, ⟨j, by simp [hj]⟩⟩
    · exact (hij (hi.trans hj.symm)).elim
  have h1 := hreg.cut z ht
  have h2 := hreg.cut (fun v => !z v) hf
  have hc1 : crossing g (fun _ => 1) z = 0 :=
    sum_eq_zero fun b _ => by simp [hz b (mem_univ b)]
  have hc2 : crossing g (fun _ => 1) (fun v => !z v) = 0 :=
    sum_eq_zero fun b _ => by simp [hz b (mem_univ b)]
  have hsum4 :
      (∑ k : Fin 4, (z (a k)).toNat) + (∑ k : Fin 4, (!z (a k)).toNat) = 4 := by
    rw [← sum_add_distrib]
    calc
      (∑ k : Fin 4, ((z (a k)).toNat + (!z (a k)).toNat)) = ∑ _ : Fin 4, 1 :=
        sum_congr rfl fun k _ => by cases z (a k) <;> rfl
      _ = 4 := by simp
  unfold outlet at h1 h2
  simp only [hc1, hc2, zero_add] at h1 h2
  omega

/-- The number of root pins at a child vertex. -/
def rootCharge {I : Type} [DecidableEq I] (a : Fin 4 → I) (i : I) : ℕ :=
  ∑ j : Fin 4, if a j = i then 1 else 0

/-- The total number of root pins on all child vertices is four. -/
theorem sum_rootCharge {I : Type} [Fintype I] [DecidableEq I] (a : Fin 4 → I) :
    ∑ i : I, rootCharge a i = 4 := by
  simp only [rootCharge]
  rw [sum_comm]
  simp

/-- The unit-weight value of `crossing` is equal to the number of cut edges. -/
theorem crossing_eq_filter_card {I B : Type} [Fintype B]
    (g : B → I × I) (z : I → Bool) :
    crossing g (fun _ => 1) z = (univ.filter fun b => z (g b).1 ≠ z (g b).2).card := by
  simp [crossing, card_filter]

/-- The outlet count is equal to the cut edge count plus the root pin charge on the `true` side. -/
theorem outlet_eq_filter_add_charge {I B : Type} [Fintype I] [Fintype B] [DecidableEq I]
    (g : B → I × I) (a : Fin 4 → I) (z : I → Bool) :
    outlet g a z = (univ.filter fun b => z (g b).1 ≠ z (g b).2).card +
      ∑ i ∈ univ.filter (fun i => z i = true), rootCharge a i := by
  have hroot : (∑ i ∈ univ.filter (fun i => z i = true), rootCharge a i) =
      ∑ j : Fin 4, (z (a j)).toNat := by
    rw [sum_filter]
    calc
      (∑ i, if z i = true then ∑ j : Fin 4, if a j = i then 1 else 0 else 0) =
          ∑ i, ∑ j : Fin 4, if a j = i then (if z i = true then 1 else 0) else 0 := by
        refine sum_congr rfl fun i _ => ?_
        cases z i <;> simp
      _ = ∑ j : Fin 4, ∑ i, if a j = i then (if z i = true then 1 else 0) else 0 := sum_comm
      _ = ∑ j : Fin 4, (z (a j)).toNat := by
        refine sum_congr rfl fun j _ => ?_
        cases h : z (a j) <;> simp [h]
  rw [outlet, crossing_eq_filter_card, hroot]

/-- Port parities that agree on the root and internal edges give an even cut sum for the edge set. -/
theorem pin_balance_indicator {I B : Type} [Fintype I] [Fintype B] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (p : Pattern) (t : I → Pattern) (S : Finset B)
    (hr : ∀ j, parity (t (u j).1) (u j).2 = parity p j)
    (he : ∀ b, (parity (t (e b).1.1) (e b).1.2 = true ↔ b ∈ S) ∧
      (parity (t (e b).2.1) (e b).2.2 = true ↔ b ∈ S))
    (f : I × Fin 4 → Bool) :
    Even ((∑ i, pins (t i) (fun j => f (i, j))) +
      (crossing e (fun b => if b ∈ S then 1 else 0) f + pins p (f ∘ u))) := by
  refine pin_balance hu p t (fun b => if b ∈ S then 1 else 0) hr (fun b => ?_) f
  by_cases hb : b ∈ S
  · simp [hb, (he b).1.mpr hb, (he b).2.mpr hb]
  · simp [hb, Bool.eq_false_iff.mpr (mt (he b).1.mp hb),
      Bool.eq_false_iff.mpr (mt (he b).2.mp hb)]

/-- Sample patterns with corner projections, half edge weights, and partition bounds give a connected rule. -/
theorem hasRule_of_samples {I B Ω : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    [Nonempty I] [Fintype Ω]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    {k : Fin 3} {c : I → Fin 3}
    {μ : Ω → ℝ} {r : Ω → Pattern} {t : Ω → I → Pattern} {S : Ω → Finset B}
    (hμ : ∀ x, 0 ≤ μ x)
    (hsum : ∑ x, μ x = 1)
    (hproj_r : Projects μ r (corner k))
    (hproj_t : ∀ i, Projects μ (fun x => t x i) (corner (c i)))
    (hhalf : ∀ b, (∑ x, if b ∈ S x then μ x else 0) = 1 / 2)
    (hpart : RailBridge.PartitionBounds (fun _ : Ω => lower e) S μ (fun _ => 1 / 12))
    (hpoint : ∀ x, (∀ j, parity (t x (u j).1) (u j).2 = parity (r x) j) ∧
      (∀ b, (parity (t x (e b).1.1) (e b).1.2 = true ↔ b ∈ S x) ∧
        (parity (t x (e b).2.1) (e b).2.2 = true ↔ b ∈ S x))) :
    HasRule u e k :=
  ParityRule.rule {
    nonneg := hμ
    total := hsum
    root := hproj_r
    outputs := fun i => ⟨corner (c i), hproj_t i, corner_valid (c i)⟩
    half := hhalf
    all_connected := regular_connected hreg
    partition := hpart
    even := fun x f => pin_balance_indicator hu (r x) (t x) (S x) (hpoint x).1 (hpoint x).2 f }

/-- A port map on a regular shore with long cuts gives a connected rule for `corner 0`. -/
theorem color_rule {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    [Nonempty I] {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    (hd : LongCuts (lower e) (Prod.fst ∘ u))
    (κ : I → Equiv.Perm (Fin 4))
    (hr : ∀ j, κ (u j).1 (u j).2 = j)
    (he : ∀ b, κ (e b).1.1 (e b).1.2 = κ (e b).2.1 (e b).2.2) :
    HasRule u e 0 := by
  obtain ⟨Ω, hΩ, μ, r, t, S, hμ, hsum, hproj_r, hproj_t, hhalf, hpoint⟩ := color_pairs κ hr he
  letI : Fintype Ω := hΩ
  have hpart : RailBridge.PartitionBounds (fun _ : Ω => lower e) S μ (fun _ => 1 / 12) := by
    refine Triangles.twelve_rank (lower e) S μ hμ hhalf hsum (rootCharge (Prod.fst ∘ u))
      (le_trans (sum_rootCharge (Prod.fst ∘ u)).le (by decide)) fun x z hn hz => ?_
    obtain ⟨hrpos, htpos, hrx, hex⟩ := hpoint x
    rw [← outlet_eq_filter_add_charge (lower e) (Prod.fst ∘ u) z]
    exact pair_outlet hu hd (r x) hrpos (t x) htpos (S x) hrx hex z hn hz
  exact hasRule_of_samples hu hreg (c := fun _ => 0) hμ hsum hproj_r hproj_t hhalf hpart
    fun x => (hpoint x).2.2

#print axioms hasRule_of_samples
#print axioms color_rule

end
end CutParityLaw
