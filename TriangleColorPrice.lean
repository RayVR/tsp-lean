import PortInduction
import TriangleFrame
import TriangleReserve
import TriangleTreePrice

/-!
# Triangle prices with a specified root edge

A perfect matching cover marks each label with frequency one third.
The same system of charges works for all members of the cover.
The bound omits the prices on the two triangles at the root edge.
-/
namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : Equiv.Perm (I × Bool)} {k : ℕ} {D : Fin (3*k) → Finset I}

theorem triangle_color_price
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h2 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      2 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hk : 0 < k) (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (i : I) (w : I × Bool → ℝ) (hw : ∀ e, 0 ≤ w e) (u : I → ℝ) :
    ∃ (B : Finset I) (S H : Finset (I × Bool)),
      (∀ p, (portDegree R S p : ZMod 2) = if p.1 ∈ B then 0 else 1) ∧
      Connected (edge R) (S ∪ H) ∧ Connected (edge R) (Sᶜ ∪ H) ∧
      (∑ e ∈ H, w e) + (∑ t ∈ B, u t) ≤ (∑ e ∈ remoteDarts R i, w e) / 6 +
        (∑ t, u t) / 3 := by
  let j₀ : Fin (3*k) := ⟨0, by omega⟩
  obtain ⟨hf, hcard⟩ := triangle_frame hR htri h2 hk hd hfreq j₀
  obtain ⟨a, ha⟩ := hf.charges (mem_univ (i,false)) hcard
  let price (j : Fin (3*k)) := ∑ p ∈ univ.filter (fun p : I × Bool => p.1 ∈ D j),
    (a p : ℝ) * min (w p) (w (R (R p)))
  have hcost : (∑ j, price j) ≤ (k : ℝ) * ∑ p ∈ remoteDarts R i, w p :=
    remote_price_sum hR htri hd hfreq j₀ i ha w hw
  have hfee : (∑ j, ∑ t ∈ D j, u t) = (k : ℝ) * ∑ t, u t := by
    calc
      _ = ∑ j, ∑ t, if t ∈ D j then u t else 0 := by simp [sum_ite_mem]
      _ = ∑ t, ∑ j, if t ∈ D j then u t else 0 := sum_comm
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [← sum_filter, sum_const, hfreq t, nsmul_eq_mul]
  have hmean : (∑ j, (price j / 2 + ∑ t ∈ D j, u t)) ≤
      ∑ _j : Fin (3*k), ((∑ e ∈ remoteDarts R i, w e) / 6 + (∑ t, u t) / 3) := by
    rw [sum_add_distrib, ← sum_div, hfee, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  obtain ⟨j, _, hmin⟩ := exists_le_of_sum_le ⟨j₀,mem_univ _⟩ hmean
  obtain ⟨S,H,hpar,hA,hB,hle⟩ := triangle_two_trees htri hd j₀ hf ha j w hw
  refine ⟨D j,S,H,hpar,hA,hB,le_trans ?_ hmin⟩
  change 2 * (∑ e ∈ H, w e) ≤ price j at hle
  linarith

#print axioms triangle_color_price

end CutParityLaw.Triangles
