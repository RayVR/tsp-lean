import IntegerEnds
import TripleStrength
import ShorePaths
import SwitchShore
import TourSymmetry

/-!
# Exact packing across a three-city boundary

Copies of one reduced tour use an integral table of endpoint counts.
All copies keep the exterior edges. The degree equations give the three internal edges.
-/

namespace FractionalCuts
open Finset TourHull
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} {m : V → V → V → ℕ}

private theorem pack_from_exterior (hm : TripleCounts q m) (r : V)
    (S : Finset V) (hs : S.card = 3) {J : Type} [Fintype J] (hc : Fintype.card J = 3 * q)
    (Z : J → V → V → ℝ) (hz : ∀ j, Z j ∈ points r)
    (he : ∀ a ∉ S, ∀ b, (∑ j, Z j a b) = ∑ k, (m a b k : ℝ)) :
    Packed r q m := by
  have hn : 3 ≤ Fintype.card V := hs ▸ card_le_univ S
  have hq := hm.positive
  let D : ℝ := 3 * q
  have hd : 0 < D := by dsimp [D]; positivity
  let z := ∑ j, D⁻¹ • Z j
  have hc' : (Fintype.card J : ℝ) = D := by simp [hc,D]
  have hh : z ∈ convexHull ℝ (points r) := by
    apply mem_convexHull_of_exists_fintype (fun _ : J => D⁻¹) Z
      (fun _ => by positivity) _ hz rfl
    rw [sum_const,card_univ,nsmul_eq_mul,hc',mul_inv_cancel₀ hd.ne']
  let y := used (fun a b c => (m a b c : ℝ) / (3 * q))
  have hout : ∀ a ∉ S, ∀ b, z a b = y a b := by
    intro a ha b
    simp only [z,sum_apply,Pi.smul_apply,smul_eq_mul,← mul_sum,he a ha,y,used,← sum_div]
    rw [div_eq_inv_mul]
  have hzy : z = y := eq_of_balanced_shore S (hull_feasible hh) hm.weights.feasible hout
    (onShoreBalanced_three S _ hs) (onShoreBalanced_three S _ hs)
  let e : Fin (3 * q) ≃ J := (Fintype.equivFinOfCardEq hc).symm
  choose P hp hP using fun j => (point_iff_cycle hn).mp (hz j)
  refine packed_iff_cycles.mpr ⟨fun s => P (e s),fun s => hp (e s),?_⟩
  intro a b
  rw [Equiv.sum_comp e (fun j => permEdge (P j) a b)]
  have hav := congrFun (congrFun hzy a) b
  simp only [z,sum_apply,Pi.smul_apply,smul_eq_mul,← mul_sum,hP,y,used,← sum_div,
    div_eq_inv_mul] at hav
  exact_mod_cast mul_left_cancel₀ (inv_ne_zero hd.ne') hav

/-- One integral table for each group of copies suffices for an exact packing.
The denominator stays the same. -/
theorem TripleCounts.pack_marker_marginals (hm : TripleCounts q m) (r : V)
    (S : Finset V) (hs : S.card = 3) (hc : 2 ≤ Sᶜ.card) (g : Fin 3 ≃ ↥S)
    {I : Type} [Fintype I] (d : I → ℕ) (hd : ∑ j, d j = 3 * q)
    (P : I → Equiv.Perm (Fin 2 ⊕ {v // v ∉ S})) (hp : ∀ j, (P j).IsCycleOn Set.univ)
    (he : ∀ a b : {v // v ∉ S}, (∑ j, d j * permEdge (P j) (.inr a) (.inr b)) =
      ∑ k, m a b k)
    (t : I → Fin 4 → Fin 3 → ℕ) (hr : ∀ j s, ∑ i, t j s i = d j)
    (hfirst : ∀ j i, t j 0 i + t j 1 i ≤ d j)
    (hsecond : ∀ j i, t j 2 i + t j 3 i ≤ d j)
    (hcover : ∀ j i, d j ≤ ∑ s, t j s i)
    (hboundary : ∀ (i : Fin 3) (b : {v // v ∉ S}),
      (∑ j, ∑ s, if markerEnd (P j) (.inl 0) (.inl 1) s = .inr b then t j s i else 0) =
        ∑ k, m (g i) b k) :
    Packed r q m := by
  choose f hvalid hf using fun j => (integer_boundary_coupling (d j) (t j)).mp
    ⟨hr j,hfirst j,hsecond j,hcover j⟩
  let J := Σ j, Fin (d j)
  have hcard : Fintype.card J = 3 * q := by
    simp only [J,Fintype.card_sigma,Fintype.card_fin,hd]
  choose Z hz ho hl using fun x : J => point_of_labeled_ends r S hs hc g (hp x.1)
    (f x.1 x.2) (hvalid x.1 x.2).1 (hvalid x.1 x.2).2.1 (hvalid x.1 x.2).2.2
  have hcross (i) (b : {v // v ∉ S}) :
      (∑ x : J, Z x (g i) b) = ∑ k, (m (g i) b k : ℝ) := by
    simp_rw [hl]
    rw [← Nat.cast_sum,← Nat.cast_sum,← hboundary,Fintype.sum_sigma]
    apply congrArg Nat.cast
    refine sum_congr rfl fun j _ => ?_
    simp only [labeledEnds]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : markerEnd (P j) (.inl 0) (.inl 1) s = .inr b
    · simpa [h] using hf j s i
    simp [h]
  refine pack_from_exterior hm r S hs hcard Z hz ?_
  intro a ha b
  by_cases hb : b ∈ S
  · obtain ⟨i,hi⟩ := g.surjective ⟨b,hb⟩
    have hi' : (g i).val = b := congrArg Subtype.val hi
    rw [← hi']
    refine Eq.trans (sum_congr rfl fun x _ => (hz x).1.symm a (g i)) ?_
    exact (hcross i ⟨a,ha⟩).trans (sum_congr rfl fun k _ =>
      congrArg Nat.cast (hm.centers (g i) a k))
  refine Eq.trans (sum_congr rfl fun x _ => ho x ⟨a,ha⟩ ⟨b,hb⟩) ?_
  rw [← Nat.cast_sum,← Nat.cast_sum,Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,he]

#print axioms TripleCounts.pack_marker_marginals

end
end FractionalCuts
