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
  have hconn : RailBridge.Connected (lower e) univ := by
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
    have hc1 : crossing (lower e) (fun _ => 1) z = 0 :=
      sum_eq_zero fun b _ => by simp [hz b (mem_univ b)]
    have hc2 : crossing (lower e) (fun _ => 1) (fun v => !z v) = 0 :=
      sum_eq_zero fun b _ => by simp [hz b (mem_univ b)]
    have hsum4 :
        (∑ k : Fin 4, (z (u k).1).toNat) + (∑ k : Fin 4, (!z (u k).1).toNat) = 4 := by
      rw [← sum_add_distrib]
      calc
        (∑ k : Fin 4, ((z (u k).1).toNat + (!z (u k).1).toNat)) = ∑ _ : Fin 4, 1 :=
          sum_congr rfl fun k _ => by cases z (u k).1 <;> rfl
        _ = 4 := by simp
    unfold outlet at h1 h2
    simp only [Function.comp_apply, hc1, hc2, zero_add] at h1 h2
    omega
  let a : I → ℕ := fun i => ∑ j : Fin 4, if (u j).1 = i then 1 else 0
  have hbudget : ∑ i, a i ≤ 12 := by
    have h4 : ∑ i, a i = 4 := by
      simp only [a]
      rw [sum_comm]
      simp
    omega
  have hpart : RailBridge.PartitionBounds (fun _ : Ω => lower e) S μ (fun _ => 1 / 12) := by
    refine Triangles.twelve_rank (lower e) S μ hμ hhalf hsum a hbudget fun x z hn hz => ?_
    obtain ⟨hrpos, htpos, hrx, hex⟩ := hpoint x
    have hout := pair_outlet hu hd (r x) hrpos (t x) htpos (S x) hrx hex z hn hz
    have hcross : (univ.filter fun b => z (lower e b).1 ≠ z (lower e b).2).card =
        crossing (lower e) (fun _ => 1) z := by
      simp [crossing, card_filter]
    have hroot : (∑ i ∈ univ.filter (fun i => z i = true), a i) =
        ∑ j : Fin 4, (z (u j).1).toNat := by
      rw [sum_filter]
      calc
        (∑ i, if z i = true then ∑ j : Fin 4, if (u j).1 = i then 1 else 0 else 0) =
            ∑ i, ∑ j : Fin 4, if (u j).1 = i then (if z i = true then 1 else 0) else 0 := by
          refine sum_congr rfl fun i _ => ?_
          cases z i <;> simp
        _ = ∑ j : Fin 4, ∑ i, if (u j).1 = i then (if z i = true then 1 else 0) else 0 :=
          sum_comm
        _ = ∑ j : Fin 4, (z (u j).1).toNat := by
          refine sum_congr rfl fun j _ => ?_
          cases h : z (u j).1 <;> simp [h]
    rw [hcross, hroot]
    simpa [outlet, Function.comp_apply] using hout
  have heven : ∀ x (f : I × Fin 4 → Bool),
      Even ((∑ i, pins (t x i) (fun j => f (i, j))) +
        (crossing e (fun b => if b ∈ S x then 1 else 0) f + pins (r x) (f ∘ u))) := by
    intro x f
    obtain ⟨_, _, hrx, hex⟩ := hpoint x
    refine pin_balance hu (r x) (t x) (fun b => if b ∈ S x then 1 else 0) hrx (fun b => ?_) f
    by_cases hb : b ∈ S x
    · simp [hb, (hex b).1.mpr hb, (hex b).2.mpr hb]
    · simp [hb, Bool.eq_false_iff.mpr (mt (hex b).1.mp hb),
        Bool.eq_false_iff.mpr (mt (hex b).2.mp hb)]
  exact ParityRule.rule {
    nonneg := hμ
    total := hsum
    root := hproj_r
    outputs := fun i => ⟨corner 0, hproj_t i, corner_valid 0⟩
    half := hhalf
    all_connected := hconn
    partition := hpart
    even := heven }

#print axioms color_rule

end
end CutParityLaw
