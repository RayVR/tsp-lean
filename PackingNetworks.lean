import NetworkTours
import CurrentPacking

/-!
# A common exceptional set replaces all edge prices

A bounded vector on each edge must give the same prescribed current
at each vertex outside one exceptional set. Averaging the costs of
its coordinates gives a term of the positive partition function.
-/

namespace RailBridge.Residues
open Finset
noncomputable section

variable {d s k L : ℕ} {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {g : E → V × V}

private theorem select_coordinate (hk : 0 < k) (z : Fin k → E → ZMod (2*s))
    (hz : ∀ e, L * (3*d * ∑ i, copies (z i e)) ≤ (4*L+1) * k)
    (w : E → ℕ) :
    ∃ i, L * (3*d * ∑ e, copies (z i e) * w e) ≤ (4*L+1) * ∑ e, w e := by
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have ht : (∑ i, L * (3*d * ∑ e, copies (z i e) * w e)) ≤
      ∑ _ : Fin k, (4*L+1) * ∑ e, w e := by
    simp only [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [sum_comm]
    simp only [mul_sum]
    apply sum_le_sum
    intro e _
    rw [← mul_sum,← mul_sum,← sum_mul,← mul_assoc (3*d),← mul_assoc L,← mul_assoc (4*L+1)]
    exact Nat.mul_le_mul_right _ (hz e)
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty ht
  exact ⟨i,hi⟩

private theorem defects_in {z : E → ZMod (2*s)} {B : Finset V}
    (hz : ∀ v, v ∉ B → current g z v = 2) :
    defects g z ≤ B.card := by
  rw [show B.card = ∑ v, if v ∈ B then 1 else 0 by simp [← card_filter]]
  apply sum_le_sum
  intro v _
  by_cases h : v ∈ B
  · rw [if_pos h]
    split <;> decide
  simp [h,hz v h]

private theorem packing_cost {s d n L D W C : ℕ}
    (hL : L = (d+1)*s) (hpos : 0 < L) (hD : L*D ≤ n) (hW : W ≤ s*(d*n))
    (hC : L*C ≤ (4*L+1)*W) :
    s*D + C ≤ n + 4*W := by
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ = s*(L*D) + L*C := by ring
    _ ≤ s*n + (4*L+1)*W := Nat.add_le_add (Nat.mul_le_mul_left _ hD) hC
    _ = s*n + W + L*(4*W) := by ring
    _ ≤ s*n + s*(d*n) + L*(4*W) := by gcongr
    _ = _ := by rw [hL]; ring

/-- A single coordinate gives the network inequality for the specified prices.
The vector and its exceptional set have no price input. -/
theorem CurrentPacking.network [NeZero (2*s)] [DecidableEq E] (hk : 0 < k)
    (h : CurrentPacking g s d ((d+1)*s) k)
    (he : Fintype.card E = d * Fintype.card V)
    (w : E → ℕ) (hw : ∀ e, w e ≤ s) :
    (2*(s:ℝ))⁻¹ ^ (Fintype.card V + 4 * ∑ e, w e) ≤ network g d s w (2*(s:ℝ))⁻¹ := by
  obtain ⟨B,z,hb,hz,ha⟩ := h
  obtain ⟨i,hi⟩ := select_coordinate hk z ha w
  have hs : 0 < s := by have := NeZero.pos (2*s); omega
  have hcost : (∑ e, w e) ≤ s*(d*Fintype.card V) := by
    rw [← he,mul_comm]
    simpa using sum_le_sum (s := univ) fun e _ => hw e
  apply network_of_energy (z := z i)
  exact packing_cost rfl (by positivity)
    ((Nat.mul_le_mul_left _ (defects_in (hz i))).trans hb) hcost hi

#print axioms CurrentPacking.network

open Layers SharedJoins

/-- At a fixed expansion rate choose a finite set of allowed vectors
before the order threshold. The graph carries no metric and no prices. -/
def PackingTest (d : ℕ) : Prop :=
  ∀ K t : ℕ, 2 ≤ t → ∃ s k N : ℕ, t ≤ s ∧ 0 < k ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E],
      3 ≤ Fintype.card V → N ≤ Fintype.card V →
      ∀ (g : E → V × V),
        Function.Injective (fun e => s((g e).1,(g e).2)) →
        (∃ z : V → Bool, ∀ e, z (g e).1 ≠ z (g e).2) →
        (∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v) →
        (∀ f : V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary g f) →
        Expands g K → CurrentPacking g s d ((d+1)*s) k

theorem packings_of_paths (hd : 0 < d) (H : PathTest (4/3) d) : PackingTest d := by
  intro _ s hs
  let L := (d+1)*s
  have hL : 0 < L := by
    have ht : 0 < s := by omega
    unfold L
    positivity
  haveI : NeZero (2*s) := ⟨by omega⟩
  refine ⟨s,4*L^3*d*(6*d)^2,2*L,le_rfl,by positivity,?_⟩
  intro V E _ _ _ hv hn g hi hz hr hc _
  obtain ⟨hconn,r,ht⟩ := graph_budget hd H hv hi hz hr hc
  exact pack_of_tours L hL hn r hconn hd (edge_count hr) ht s

theorem networks_of_packings (h : PackingTest d) : NetworkBound d := by
  intro K t ht
  obtain ⟨s,k,N,hst,hk,H⟩ := h K t ht
  haveI : NeZero (2*s) := ⟨by omega⟩
  refine ⟨s,inferInstance,hst,N,?_⟩
  intro V E _ _ _ _ hv hn g hi hz hr hc hK w hw
  exact (H V E hv hn g hi hz hr hc hK).network hk (edge_count hr) w (fun e => (hw e).2)

theorem paths_iff_packings (hd : 2 ≤ d) : PathTest (4/3) d ↔ PackingTest d :=
  ⟨packings_of_paths (by omega),fun h => paths_of_networks hd (networks_of_packings h)⟩

#print axioms paths_iff_packings

end
end RailBridge.Residues

namespace SymmetricLimits
open RailBridge.Layers RailBridge.Residues

theorem half_integral_iff_packings : HalfIntegralBound ↔ PackingTest 2 :=
  half_integral_iff_paths.trans (paths_iff_packings (by decide))

theorem four_thirds_iff_packings (b : ℕ) :
    FourThirdsBound ↔ ∀ d : ℕ, b < d → PackingTest d := by
  constructor
  · exact fun h d hd => packings_of_paths (by omega) ((four_thirds_iff_paths b).mp h d hd)
  intro h
  exact (four_thirds_iff_paths (b+1)).mpr fun d hd => (paths_iff_packings (by omega)).mpr
    (h d (by omega))

#print axioms half_integral_iff_packings
#print axioms four_thirds_iff_packings

end SymmetricLimits
