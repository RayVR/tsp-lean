import TwinOrientation
import TwinParity
import SquareBits

/-!
# The two orders of repair

One end of each matched pair has a selected leg before the repair.
The two orders exchange the roles of the ends.
For each order, two complementary choices preserve this condition.
-/

namespace RailBridge

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem change_bit (a b c d s : Bool)
    (h : (a ^^ c) ≠ (b ^^ d)) :
    ((a ^^ s) == c) ≠ ((b ^^ s) == d) := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> cases s <;> decide

theorem square_orders
    (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool) (D : Finset I)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (hD : ∀ p : I × Bool, (if p.1 ∈ D then 1 else 0) +
      (if (R p).1 ∈ D then 1 else 0) + (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ)) :
    ∃ (u : I × Bool → Bool) (z : Bool → I × Bool → Bool),
      (∀ p, u p ≠ u (twin p)) ∧
      (∀ d (p : I × Bool), p.1 ∉ D → z d p ≠ z d (twin p)) ∧
      ∀ d s (p : I × Bool), p.1 ∈ D → (u p ^^ d) = true →
        let y := innerBit R t D (crossBit D (z d) s)
        y (R p) ≠ y (R (R p)) := by
  let W := {p : I × Bool // p.1 ∈ D}
  let U := {p : I × Bool // p.1 ∉ D}
  let M : W → W := fun i => ⟨twin i.val, i.property⟩
  have hm : Function.Involutive M := fun i => Subtype.ext (twin_twin i.val)
  have hn (i : W) : M i ≠ i := fun h => twin_ne i.val (congrArg Subtype.val h)
  let e : W × Bool ≃ U := legEquiv R D htri hD
  let N : U → U := fun i => ⟨twin i.val, i.property⟩
  let G := fun j => e.symm (N (e j))
  have hg : Function.Involutive G := by
    intro j
    simp only [G, Equiv.apply_symm_apply]
    have h : N (N (e j)) = e j := Subtype.ext (twin_twin _)
    rw [h, Equiv.symm_apply_apply]
  have hne (j : W × Bool) : j.1 ≠ (G j).1 := by
    have hi := leg_twin_ne R D htri hD hR (e j).val (e j).property
    have hu : (e.symm (e j)).1 ≠ (G j).1 := fun h => hi (congrArg Subtype.val h)
    simpa only [Equiv.symm_apply_apply] using hu
  obtain ⟨T, ht, hb⟩ := twin_orientation M hm hn G hg hne
  let u := fun p : I × Bool => if hp : p.1 ∈ D then T ⟨p, hp⟩ else p.2
  let h := fun j => rightDouble R t D (e j).val
  have ha (d : Bool) := twin_parity G hg hne T (!d) (fun f hf => hb f hf (!d)) h
  choose Z hZ hz using ha
  let z := fun d (p : I × Bool) => if hp : p.1 ∉ D then Z d (e.symm ⟨p, hp⟩) else false
  refine ⟨u, z, ?_, ?_, ?_⟩
  · intro p
    by_cases hp : p.1 ∈ D
    · simp only [u, twin_fst, dif_pos hp]
      exact (ht ⟨p, hp⟩).symm
    · simp [u, twin, hp]
  · intro d p hp
    simp only [z, twin_fst, dif_pos hp]
    have h₀ := hZ d (e.symm ⟨p, hp⟩)
    simp only [G, Equiv.apply_symm_apply] at h₀
    exact h₀
  · intro d s p hp hu y
    let i : W := ⟨p, hp⟩
    have hi : T i = !d := by
      simp only [u, dif_pos hp] at hu
      cases d <;> simpa [i] using hu
    have hj (k) : y (leg R p k) = ((Z d (i, k) ^^ s) == h (i, k)) := by
      have he : leg R p k = (e (i, k)).val := rfl
      rw [he]
      have hx := (e (i, k)).property
      simp [y, innerBit, crossBit, hx, z, h]
    change y (leg R p false) ≠ y (leg R p true)
    rw [hj, hj]
    exact change_bit _ _ _ _ _ (hz d i hi)

#print axioms square_orders

end RailBridge
