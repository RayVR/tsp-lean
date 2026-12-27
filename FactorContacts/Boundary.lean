import FactorContacts.Regions

/-!
# Two estimates for the boundary of the extended set

For each outside vertex, count the edges to large parts.
If the vertex enters the set, charge its remaining edges instead.
The other estimate counts contacts from vertices that stay outside.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {e : E} {B : Finset V}

def sideCost (t p : ℕ) : ℕ := if t ≤ p then 4 - p else p

def lowCost (p h : ℕ) : ℕ := if p < 2 then p + h else 0

theorem reach_bound (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (L : Finset V) (t : ℕ) :
    (border g (reach g L t)).card ≤
      ∑ v ∈ Lᶜ, sideCost t (portsTo g L v).card := by
  let M := near g L t
  let C v := (portsTo g L v).card
  have hu := border_union g (near_disjoint g L t)
  have hc := paid_counts hg hl M
  rw [← external_ports hl (near_disjoint g L t),← FactorSwap.ports_sum g hl L] at hu
  have hsum : (∑ v ∈ Lᶜ, sideCost t (C v)) + 2 * (∑ v ∈ M, C v) =
      (∑ v ∈ Lᶜ, C v) + 4 * M.card := by
    have h1 : 4 * M.card = ∑ _v ∈ M, 4 := by rw [sum_const,smul_eq_mul,mul_comm]
    rw [h1,mul_sum]
    unfold M near
    rw [sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have h : C v ≤ 4 := ports_le hg _ _
    change sideCost t (C v) + (if t ≤ C v then 2 * C v else 0) =
      C v + (if t ≤ C v then 4 else 0)
    unfold sideCost
    split <;> omega
  unfold reach
  unfold C M at *
  omega

omit [Fintype V] in
theorem split_ports (hv : v ∉ A ∪ B) : portsTo g (A ∪ B) v = portsTo g A v ∪ portsTo g B v := by
  obtain ⟨ha,hb⟩ := not_or.mp (fun h => hv (mem_union.mpr h))
  ext e
  by_cases he : e ∈ star g v
  · simp [portsTo,he,tip_in ha he,tip_in hb he,tip_in hv he]
  simp [portsTo,he]

omit [Fintype V] in
theorem disjoint_ports (hd : Disjoint A B) (ha : v ∉ A) (hb : v ∉ B) :
    Disjoint (portsTo g A v) (portsTo g B v) :=
  disjoint_left.mpr fun _ h h' => disjoint_left.mp hd (tip_large ha h) (tip_large hb h')

theorem ports_together (hg : Quartic g) (hv : v ∉ reach g L 2) :
    (portsTo g L v).card + (portsTo g (near g L 2) v).card ≤ 4 := by
  have h := ports_le hg (reach g L 2) v
  unfold reach at h
  rw [split_ports hv,card_union_of_disjoint (disjoint_ports (near_disjoint _ _ _)
    (fun h => hv (mem_union_left _ h)) (fun h => hv (mem_union_right _ h)))] at h
  exact h

theorem low_bound (hl : ∀ e, (g e).1 ≠ (g e).2) (L : Finset V) :
    (border g (reach g L 2)).card ≤
      ∑ v ∈ Lᶜ, lowCost (portsTo g L v).card (portsTo g (near g L 2) v).card := by
  have he : (reach g L 2)ᶜ = Lᶜ.filter fun v => (portsTo g L v).card < 2 := by
    ext
    simp only [mem_compl,outside_reach,mem_filter]
  rw [← FactorSwap.ports_sum g hl]
  unfold lowCost
  rw [← sum_filter,← he]
  refine sum_le_sum fun v hv => ?_
  unfold reach
  rw [split_ports (mem_compl.mp hv)]
  exact card_union_le _ _

end
end RailBridge.FactorSwap
