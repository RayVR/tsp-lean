import RepairRelation
import SignedRank

/-!
# A cut equation at the joint price optimum

Keep each test with its cheaper value. Give a linear list of tests
on the other changes. A nonzero result must save more in charges
than the price of a proposed addition to the repair. If the list
has sufficient rank, a combination of satisfied tests gives a cut
equation that avoids this larger repair.
-/

namespace RailBridge.Paired
open Finset Uniform Module
open scoped Classical
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E J I W : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [Fintype I] [AddCommGroup W] [Module 𝔽 W]
    {g : E → V × V} {u : V} {r : Fin 4 → E} {s : Fin 4}
    {K : Submodule 𝔽 (E → 𝔽)} {x : I → E → Bool} {H : I → Finset E}
    {c : (E → Bool) → ℝ} {w : E → ℝ} {ρ : ℝ} {q : I → ℝ}
    {a b : J → E} {t : J → ℝ} {S : Finset J}

/-- A combination of satisfied comparisons reads a nonzero cut
in one color. This applies to each purchase U. The savings test
uses the total of all coefficients whose comparisons change. -/
theorem BalancedTest.signed_relation (h : BalancedTest g u r s w c ρ q x H)
    (o : Rest u) (hr : ∀ j, r j ∈ star g u) {i : I} (hi : 0 < q i)
    (hc : ∀ y, Parity g y → c y = ∑ j, t j * (2 - 3 * diff (y (a j)) (y (b j))))
    (hs : ∀ j, j ∈ S ↔ t j ≠ 0 ∧ (0 < t j ↔ x i (a j) ≠ x i (b j)))
    (hk : ∀ z, z ∈ K ↔ z ∈ rootCycles (rootGraph u g) ∧ ∀ j ∈ S, z (a j) = z (b j))
    (U : Finset E) (R : K →ₗ[𝔽] W) (hn : 0 < finrank 𝔽 (LinearMap.range R))
    (hd : (clusters (interior (rootGraph u g) o) (H i ∪ U) univ).parts.card ≤
      finrank 𝔽 (LinearMap.range R) + 1)
    (hp : ∀ z : K, R z ≠ 0 → 2 * (∑ e ∈ U \ H i, w e) <
      ∑ j, if z.val (a j) = z.val (b j) then 0 else |t j|) :
    let G := interior (rootGraph u g) o
    ∃ (p : Rest u → 𝔽) (v : S → 𝔽), p o = 0 ∧ p ≠ 0 ∧
      (∀ e ∈ H i ∪ U, Binary.diff G p e = 0) ∧
      (∃ z ∈ rootCycles (rootGraph u g), (∑ j : S, v j * (z (a j) - z (b j))) ≠ 0) ∧
      ∀ z ∈ rootCycles (rootGraph u g),
        (∑ e, z e * (x i e).toNat * Binary.diff G p e) =
          ∑ j : S, v j * (z (a j) - z (b j)) := by
  intro G
  let d (e : E) : Dual 𝔽 (E → 𝔽) := LinearMap.proj e
  let A (j : S) := d (a j) - d (b j)
  have hm (z) : z ∈ K ↔ z ∈ rootCycles (rootGraph u g) ∧ ∀ j : S, A j z = 0 := by
    simp [hk,A,d,sub_eq_zero]
  have hh (l) : Away g u (color (x i) l ∪ (H i ∪ U)) := by
    apply rootGraph_away.mp
    apply away_of_interior (r := o)
    exact connected_mono ((rootGraph_away.mpr (h.away i l)).interior o)
      (union_subset_union Subset.rfl subset_union_left)
  refine repair_relation o hh A hm R hn hd (fun z hz hc' => ?_)
  let y e := x i e ^^ decide (z.val e = 1)
  obtain ⟨hf,he⟩ := (hk _).mp z.property
  have hy : Parity g y := (h.even i).xor (Binary.flow_parity (original_flow ⟨z.val,hf⟩))
  have hr' : y ∘ r = x i ∘ r := by
    funext j
    have hz := hf.2 (r j) (by rw [live_root_star]; exact hr j)
    simp [y,hz]
  obtain ⟨_,hrow,hmin⟩ := h.optimal i hi
  have bound := hmin y (H i ∪ U) hy hc' (by rw [hr']; exact hrow)
  rw [show H i ∪ U = H i ∪ (U \ H i) by ext; simp,
    sum_union disjoint_sdiff_self_right] at bound
  have hs' : c (x i) - c y = 3 * ∑ j, if z.val (a j) = z.val (b j) then 0 else |t j| := by
    rw [hc _ hy,hc _ (h.even i)]
    exact signed_saving (fun j ht hj => he _ ((hs j).mpr ⟨ht,hj⟩))
  linarith only [hp z hz,bound,hs']

#print axioms BalancedTest.signed_relation
end
end RailBridge.Paired
