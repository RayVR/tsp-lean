import PartnerPatterns
import PartnerOutlet
import SixRank
import ColorRule

/-!
# Connected rule for a root and partner

A color map with a partner child gives six equal-weight samples.
`six_rank` gives the partition inequalities from the outlet bounds.
These results give a connected rule for corner `1` or `2`.
-/

namespace CutParityLaw

open Finset

noncomputable section

/-- A color map with a partner child on a regular shore with long cuts gives a connected rule. -/
theorem partner_rule {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    (hd : LongCuts (lower e) (Prod.fst ∘ u))
    (hinj : Function.Injective (Prod.fst ∘ u))
    (h10 : 10 ≤ Fintype.card I)
    (v : I) (hv0 : (u 0).1 = v)
    (κ : I → Fin 4 → Fin 4)
    (p q : Pattern) (hp : p.1 = 0 ∨ p.1 = 1) (hq : q.1 = 0 ∨ q.1 = 1)
    (hbij : ∀ i, i ≠ v → Function.Bijective (κ i))
    (hr : ∀ j, κ (u j).1 (u j).2 = if parity p j then 2 else 3)
    (hv : ∀ j, κ v j = if parity q j then 2 else 3)
    (he : ∀ b, κ (e b).1.1 (e b).1.2 = κ (e b).2.1 (e b).2.2) :
    HasRule u e (if p.1 = 1 then 1 else 2) := by
  haveI : Nonempty I := ⟨v⟩
  obtain ⟨r, t, S, hproj_r, hproj_t, hfreq, hpoint, hpos, h4, h5, h45⟩ :=
    partner_patterns v κ p q hp hq hbij hr hv he
  have hhalf : ∀ b, (∑ x : Fin 6, if b ∈ S x then (1 / 6 : ℝ) else 0) = 1 / 2 := by
    intro b
    rw [← sum_filter, sum_const, hfreq b]
    norm_num
  have hpart : RailBridge.PartitionBounds (fun _ : Fin 6 => lower e) S
      (fun _ => 1 / 6) (fun _ => 1 / 12) := by
    refine Triangles.six_rank (lower e) S hfreq (rootCharge (Prod.fst ∘ u))
      (le_of_eq (sum_rootCharge (Prod.fst ∘ u))) v fun x z hn hz => ?_
    rw [← outlet_eq_filter_add_charge (lower e) (Prod.fst ∘ u) z,
      ← crossing_eq_filter_card (lower e) z]
    obtain ⟨hrx, hex⟩ := hpoint x
    by_cases hx4 : x = 4
    · subst hx4
      rcases partner_outlet_false hu hd hinj h10 v hv0 (r 4) h4.1 (t 4) h4.2
          (fun i hi => (h45 i hi).1) (S 4) hrx hex z hn hz with h12 | ⟨hT, h3⟩ | ⟨hF, h3⟩
      · exact Or.inl h12
      · exact Or.inr ⟨rfl, Or.inl hT, h3⟩
      · exact Or.inr ⟨rfl, Or.inr hF, h3⟩
    · by_cases hx5 : x = 5
      · subst hx5
        exact Or.inl (partner_outlet_true hu hd v hv0 (r 5) h5.1 (t 5) h5.2
          (fun i hi => (h45 i hi).2) (S 5) hrx hex z hn hz)
      · obtain ⟨hrpos, htpos⟩ := hpos x hx4 hx5
        exact Or.inl (pair_outlet hu hd (r x) hrpos (t x) htpos (S x) hrx hex z hn hz)
  exact hasRule_of_samples hu hreg
    (c := fun i => if i = v then (if q.1 = 1 then 1 else 2) else 0)
    (fun _ => by norm_num) (by norm_num) hproj_r hproj_t hhalf hpart hpoint

#print axioms partner_rule

end
end CutParityLaw
