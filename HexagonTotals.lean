import HexagonEdges
import HexagonPattern
import HexagonBits
import HexagonMeans
import HexagonCorrection

/-!
# Total edge counts for all walks and bit selections

Each vertex has an independent choice of corrections. A common choice of edge bits gives the required local averages.
-/

namespace Hexagon

open Finset
open scoped Classical

/-- The corrections keep each total count at or below its limit. -/
theorem total_counts {V E J : Type} [Fintype E] [Fintype J] [Nontrivial V] (w : Wiring V E)
    (k : ℕ) (hk : Fintype.card J = 9*k) (m : J → E → ℕ)
    (hm : ∀ j, Walk w (m j)) (hc : ∀ e, (∑ j, m j e) ≤ 8*k) :
    ∃ q : J → V → Option Slot, ∀ a : Label V E,
      (∑ j, ∑ r : E → Bool, w.count (m j) (q j) r a) ≤ k * Fintype.card (E → Bool) * cap a := by
  have hcorr := fun v : V =>
    corrections k hk (fun j i => m j (w.edge v i))
      (fun j hp i => by
        dsimp only
        have hd : ∀ s, m j (w.edge v s) ≤ 2 := fun s => (hm j).bound (w.edge v s)
        have hne1 : m j (w.edge v i) ≠ 1 := (pair_spec _ hd ((hm j).even v)).1 hp i
        have hle := hd i
        omega)
      (fun j => Classical.byContradiction fun h0 => by
        have hz : ∀ i, m j (w.edge v i) = 0 := fun i =>
          Nat.eq_zero_of_not_pos fun hpos => h0 ⟨i, hpos⟩
        obtain ⟨u, huv⟩ := exists_ne v
        have hconn : ∀ e, 0 < m j e → decide ((w.ends e).1 = v) = decide ((w.ends e).2 = v) := by
          intro e he
          have hne : ∀ s : Bool, (w.port (e, s)).1 ≠ v := by
            intro s hs
            have hpe := w.port_edge e s
            rw [hs] at hpe
            have hzi := hz (w.port (e, s)).2
            rw [hpe] at hzi
            omega
          simp [Wiring.ends, hne false, hne true]
        have heq := (hm j).connected (fun t => decide (t = v)) hconn u v
        simp [huv] at heq)
      (fun i => hc (w.edge v i))
  choose qv hlegal hunit hheavy using hcorr
  refine ⟨fun j v => qv v j, fun a => ?_⟩
  rcases a with ⟨v, i⟩ | ⟨v, i⟩ | ⟨e, b⟩
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
    calc
      8 * (∑ j, ∑ r : E → Bool, w.count (m j) (fun v => qv v j) r (.inl (v, i)))
          = ∑ j, 8 * (∑ r : E → Bool,
              unitCount (pair (m j ∘ w.edge v)) (qv v j) (w.view v r) i) := by
            simp only [Wiring.count, mul_sum]
      _ = ∑ j, Fintype.card (E → Bool) *
              (∑ t : Slot → Bool, unitCount (pair (m j ∘ w.edge v)) (qv v j) t i) :=
            sum_congr rfl fun j _ =>
              w.view_sum v (fun t => unitCount (pair (m j ∘ w.edge v)) (qv v j) t i)
      _ = Fintype.card (E → Bool) *
              (∑ j, ∑ t : Slot → Bool, unitCount (pair (m j ∘ w.edge v)) (qv v j) t i) :=
            (mul_sum _ _ _).symm
      _ = Fintype.card (E → Bool) *
              (∑ j, if pair (m j ∘ w.edge v) = none then
                (if qv v j = none then 8 else 16) else 10) := by
            congr 1
            exact sum_congr rfl fun j _ => unit_sum (pair (m j ∘ w.edge v)) (qv v j) i
      _ ≤ Fintype.card (E → Bool) * (96 * k) := Nat.mul_le_mul_left _ (hunit v)
      _ = 8 * (k * Fintype.card (E → Bool) * cap (.inl (v, i))) := by
            simp only [cap]
            ring
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
    calc
      8 * (∑ j, ∑ r : E → Bool, w.count (m j) (fun v => qv v j) r (.inr (.inl (v, i))))
          = ∑ j, 8 * (∑ r : E → Bool,
              heavyCount (m j ∘ w.edge v) (qv v j) (w.view v r) i) := by
            simp only [Wiring.count, mul_sum]
      _ = ∑ j, Fintype.card (E → Bool) *
              (∑ t : Slot → Bool, heavyCount (m j ∘ w.edge v) (qv v j) t i) :=
            sum_congr rfl fun j _ =>
              w.view_sum v (fun t => heavyCount (m j ∘ w.edge v) (qv v j) t i)
      _ = Fintype.card (E → Bool) *
              (∑ j, ∑ t : Slot → Bool, heavyCount (m j ∘ w.edge v) (qv v j) t i) :=
            (mul_sum _ _ _).symm
      _ ≤ Fintype.card (E → Bool) *
              (∑ j, ((if pair (m j ∘ w.edge v) = none then
                  (if m j (w.edge v i) = 2 then 0 else 8) else 6) +
                (if qv v j = none then 0 else 8) - (if qv v j = some i then 16 else 0))) := by
            refine Nat.mul_le_mul_left _ (sum_le_sum fun j _ => ?_)
            exact heavy_sum (m j ∘ w.edge v) (qv v j) (hlegal v j) i
      _ ≤ Fintype.card (E → Bool) * (64 * k) := Nat.mul_le_mul_left _ (hheavy v i)
      _ = 8 * (k * Fintype.card (E → Bool) * cap (.inr (.inl (v, i)))) := by
            simp only [cap]
            ring
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      2 * (∑ j, ∑ r : E → Bool, w.count (m j) (fun v => qv v j) r (.inr (.inr (e, b))))
          = ∑ j, 2 * (∑ r : E → Bool, lightCount (m j e) (r e) b) := by
            simp only [Wiring.count, mul_sum]
      _ = ∑ j, Fintype.card (E → Bool) * m j e :=
            sum_congr rfl fun j _ => light_sum e (m j e) ((hm j).bound e) b
      _ = Fintype.card (E → Bool) * (∑ j, m j e) := (mul_sum _ _ _).symm
      _ ≤ Fintype.card (E → Bool) * (8 * k) := Nat.mul_le_mul_left _ (hc e)
      _ = 2 * (k * Fintype.card (E → Bool) * cap (.inr (.inr (e, b)))) := by
            simp only [cap]
            ring

#print axioms total_counts

end Hexagon
