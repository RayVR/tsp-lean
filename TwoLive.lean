import PortMixture
import PairAnchors

/-!
# Two vertices with the two colors

At each vertex, mark two incident edges. In the law below, these two edges
have different colors with probability two thirds. Each color must connect all
the vertices at which it occurs. These paths can use the full graph.
-/

namespace RailBridge.Paired
open Finset PairRank
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Select adjacent vertices `s` and `t`. Each color must occur at `s` and at
a third fixed vertex. At `t`, agreement on the marked pair
requires agreement on the full star. -/
def TwoLive (g : E → V × V) : Prop :=
  ∀ s t, s ≠ t → (star g s ∩ star g t).Nonempty →
    ∀ A B : V → E, (∀ v, A v ∈ star g v ∧ B v ∈ star g v ∧ A v ≠ B v) →
    ∃ a, s ≠ a ∧ t ≠ a ∧
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (x : I → E → Bool),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, Parity g (x i)) ∧
      (∀ i c (z : V → Bool), Flat g (color (x i) c) z → ∀ u v,
        (∃ d ∈ star g u, x i d = c) → (∃ d ∈ star g v, x i d = c) → z u = z v) ∧
      (∀ i c, ∃ d ∈ star g s, x i d = c) ∧
      (∀ i c, ∃ d ∈ star g a, x i d = c) ∧
      (∀ v, sep p x (A v) (B v) = 2/3) ∧
      (∀ v, ∀ d ∈ star g v, ∀ f ∈ star g v, sep p x d f ≤ 2/3) ∧
      (∀ i, x i (A t) = x i (B t) → ∀ d ∈ star g t, x i d = x i (A t))

variable {g : E → Option V × Option V} {e : Fin 4 → E}
    {I : Type} [Fintype I] {x : I → E → Bool} {p : I → ℝ}

theorem Ports.incident (he : Ports g e) (j : Fin 4) : e j ∈ star g none := by
  rw [← he.2]
  exact mem_image_of_mem _ (mem_univ j)

theorem Ports.extend_marks (he : Ports g e) {A B : V → E}
    (h : ∀ v, A v ∈ star g (some v) ∧ B v ∈ star g (some v) ∧ A v ≠ B v)
    (k : Fin 3) :
    ∀ v, Option.elim' (e 0) A v ∈ star g v ∧ Option.elim' (e k.succ) B v ∈ star g v ∧
      Option.elim' (e 0) A v ≠ Option.elim' (e k.succ) B v := by
  rintro (_|v)
  · exact ⟨he.incident _,he.incident _,he.1.ne (Ne.symm (Fin.succ_ne_zero k))⟩
  · exact h v

theorem Ports.shared (he : Ports g e) {j : Fin 4} {v : V}
    (h : g (e j) = (none,some v) ∨ g (e j) = (some v,none)) :
    (star g none ∩ star g (some v)).Nonempty := by
  refine ⟨e j,mem_inter.mpr ⟨he.incident j,?_⟩⟩
  rcases h with h|h <;> simp [star,h]

theorem Ports.live (he : Ports g e) {y : E → Bool} (hy : Parity g y)
    (hs : ∀ c, ∃ d ∈ star g none, y d = c) : cutState (y ∘ e) ≠ 0 := by
  intro hz
  obtain ⟨d,hd,hc⟩ := hs (!(y (e 0)))
  rw [← he.2] at hd
  obtain ⟨j,_,rfl⟩ := mem_image.mp hd
  have h : y (e 0) = y (e j) := by
    refine Fin.cases rfl (fun k => ?_) j
    exact (state_same _ (he.even hy) k).mpr (.inl hz)
  rw [← h] at hc
  cases y (e 0) <;> simp_all

theorem live_masses (he : Ports g e) (ht : ∑ i, p i = 1)
    (hx : ∀ i, Parity g (x i)) (hs : ∀ i, cutState (x i ∘ e) ≠ 0)
    (hu : ∀ d ∈ star g none, ∀ f ∈ star g none, sep p x d f ≤ 2/3) :
    ∀ k, (∑ i, if cutState (x i ∘ e) = k then p i else 0) = omitState 0 k := by
  let w := fun k => ∑ i, if cutState (x i ∘ e) = k then p i else 0
  have hw : ∑ k, w k = 1 := by
    unfold w
    rw [sum_comm]
    simpa only [sum_ite_eq,mem_univ,if_true] using ht
  have hz : w 0 = 0 := by simp [w,hs]
  have hmin (j : Fin 3) : 1/3 ≤ w j.succ := by
    have h : w 0 + w j.succ + sep p x (e 0) (e j.succ) = 1 := state_mass p x ht he hx j
    linarith [hu _ (he.incident 0) _ (he.incident j.succ)]
  have h₁ : 1/3 ≤ w 1 := hmin 0
  have h₂ : 1/3 ≤ w 2 := hmin 1
  have h₃ : 1/3 ≤ w 3 := hmin 2
  rw [Fin.sum_univ_four] at hw
  intro k
  change w k = _
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl
  · exact hz
  · exact (show w 1 = 1/3 by linarith)
  · exact (show w 2 = 1/3 by linarith)
  · exact (show w 3 = 1/3 by linarith)

#print axioms live_masses

end
end RailBridge.Paired
