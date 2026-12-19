import ThirdConnection
import ComplementaryTour

/-!
# Complementary repairs for cycles of half edges

The chosen sides give the required parity at the ends of each unit path.
Every nonconstant cut that respects these sides has twelve or more edges.
The cheaper of two complementary choices leaves room for two copies of a connection.
-/

namespace CyclePorts

open Finset RailBridge RailMixture TSPRealTours

variable {E W : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype W] [DecidableEq W] [Nontrivial W]

/-- The estimate charges an extra copy of each path in M. -/
theorem repair_cycles (r : W) (L : E → List W) (hcover : ∀ v, ∃ e, v ∈ L e)
    (hL : ∀ e, 2 ≤ (L e).length)
    (C : Equiv.Perm (E × Bool)) (M : Finset E) (S : Finset (E × Bool))
    (hpar : ∀ P ∈ ({S,Sᶜ} : Finset (Finset (E × Bool))),
      ∀ j, (portDegree C P j : ZMod 2) = if j.1 ∈ M then 0 else 1)
    (hcut : ∀ P ∈ ({S,Sᶜ} : Finset (Finset (E × Bool))),
      ∀ g : E → Bool, (∃ i j, g i ≠ g j) → (∀ j ∈ P, g j.1 = g (C j).1) →
      12 ≤ (univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card)
    (c : W → W → ℝ) (cs : ∀ u v, c u v = c v u) (cz : ∀ u, c u u = 0)
    (ct : ∀ u v z, c u z ≤ c u v + c v z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (∑ e, line c (L e)) + (∑ e ∈ M, line c (L e)) +
      (1/2 + (2 - 2 / (Fintype.card E : ℝ)) / 12) * portSum r L C c := by
  let tag := fun j => (j.1,(C j).1)
  let link := fun j => (portCity r L j,portCity r L (C j))
  let w := fun j => c (link j).1 (link j).2
  have hw (j) : 0 ≤ w j := by
    have h := ct (link j).1 (link j).2 (link j).1
    rw [cz,cs (link j).2] at h
    unfold w
    linarith
  have hloc (j) : (link j).1 ∈ L (tag j).1 ∧ (link j).2 ∈ L (tag j).2 :=
    ⟨portCity_mem r L hL j,portCity_mem r L hL (C j)⟩
  obtain ⟨P,hP,hsmall⟩ : ∃ P ∈ ({S,Sᶜ} : Finset (Finset (E × Bool))),
      (∑ j ∈ P, w j) ≤ ∑ j ∈ Pᶜ, w j := by
    rcases le_total (∑ j ∈ S, w j) (∑ j ∈ Sᶜ, w j) with h | h
    · exact ⟨S,by simp,h⟩
    exact ⟨Sᶜ,by simp,by simpa using h⟩
  let u (j) := if j ∈ P then 0 else w j
  have hu (j) : 0 ≤ u j := by
    unfold u
    split
    · exact le_rfl
    exact hw j
  obtain ⟨F,hconn,hcost⟩ := cheap_connection tag 12 (by decide) P (hcut P hP) u hu
  have hconn' : Connected tag (P ∪ (F \ P)) := by simpa [union_sdiff_self_eq_union] using hconn
  obtain ⟨l,hl,hwalk⟩ := fixed_walk r L hcover hL tag link hloc Mᶜ P (F \ P)
    (fun f => factor_parity C P M (hpar P hP) (f ∘ portCity r L)) hconn'
  refine ⟨l,hl,?_⟩
  have h := hwalk c cs cz ct
  rw [compl_compl] at h
  have hcost' :
      (∑ j ∈ F \ P, w j) ≤ (2 - 2 / (Fintype.card E : ℝ)) / 12 * ∑ j ∈ Pᶜ, w j := by
    simpa only [u,compl_eq_univ_sdiff,sdiff_eq_filter,sum_filter,ite_not,Nat.cast_ofNat]
      using hcost
  let t := (2 - 2 / (Fintype.card E : ℝ)) / 12
  have ht : t ≤ 1/2 := by
    unfold t
    linarith [show 0 ≤ 2 / (Fintype.card E : ℝ) by positivity]
  apply le_trans h
  change _ + (∑ j ∈ P, w j) + 2 * (∑ j ∈ F \ P, w j) ≤ _ + (1/2 + t) * (∑ j, w j)
  rw [← sum_add_sum_compl P w]
  change (∑ j ∈ F \ P, w j) ≤ t * ∑ j ∈ Pᶜ, w j at hcost'
  linarith only [hcost',mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hsmall)]

#print axioms repair_cycles

end CyclePorts
