import TerminalProjection
import InteriorEdgeRank

/-!
# Nonroot vertices at the one-third limit

Count each missing color on the initial star. Include the root edges.
Only paths and the rank test use the graph without the root.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    {g : E → Option V × Option V} {p : I → ℝ} {x : I → E → Bool}

theorem incident_color (g : E → Option V × Option V) (r : V) (x : E → Bool) (c : Bool)
    (d : E) (hd : d ∈ color x c) (hne : (interior g r d).1 ≠ (interior g r d).2) :
    let A := univ.filter fun v => ∀ e ∈ star g (some v), x e ≠ c
    (interior g r d).1 ∉ A ∧ (interior g r d).2 ∉ A := by
  intro A
  have hc := (mem_filter.mp hd).2
  rcases he : g d with ⟨_|u,_|v⟩ <;> simp [interior,he] at hne ⊢
  constructor
  · exact fun hm => (mem_filter.mp hm).2 d (by simp [star,he,Ne.symm hne]) hc
  · exact fun hm => (mem_filter.mp hm).2 d (by simp [star,he,hne]) hc

/-- At each omitted vertex, the total weight of missing colors is one third.
Each other color must have a path to a terminal in the graph without the root. -/
theorem color_rank_on_terminals (r : V) {T : Finset V} (hT : T.Nonempty)
    (hp : ∀ i, 0 ≤ p i)
    (hs : ∀ v ∉ T, (∑ j : I × Bool, if ∀ e ∈ star g (some v), x j.1 e ≠ j.2
      then p j.1 else 0) = 1/3) :
    ColorRank (interior g r) p x ↔
      (∀ i, 0 < p i → ∀ v ∉ T, ∀ c, (∃ e ∈ star g (some v), x i e = c) →
        ∃ u ∈ T, (paths (interior g r) (color (x i) c) univ).r v u) ∧
      RankBound id (fun j : I × Bool => univ.filter fun d : T × T =>
        (paths (interior g r) (color (x j.1) j.2) univ).r d.1.val d.2.val)
        (fun j => p j.1) (1/3) := by
  unfold ColorRank
  rw [rank_on_terminals hT (g := interior g r)
    (S := fun j : I × Bool => color (x j.1) j.2) (p := fun j => p j.1) (t := 1/3)
    (fun j => hp j.1)
    (A := fun j => univ.filter fun v => ∀ e ∈ star g (some v), x j.1 e ≠ j.2)
    (fun j => incident_color g r (x j.1) j.2) (fun v hv => by simpa using hs v hv)]
  apply and_congr_left'
  simp only [Prod.forall,mem_filter,mem_univ,true_and,not_forall,not_not,ne_eq,exists_prop]
  exact ⟨fun h i hi v hv c => h i c hi v hv, fun h i c hi v hv => h i hi v hv c⟩

/-- At the limit for all vertices, each color must connect all vertices or have no edges except loops. -/
theorem color_rank_at_limit (r : V) (hp : ∀ i, 0 ≤ p i)
    (hs : ∀ v, (∑ j : I × Bool, if ∀ e ∈ star g (some v), x j.1 e ≠ j.2
      then p j.1 else 0) = 1/3) :
    ColorRank (interior g r) p x ↔
      ∀ i c, 0 < p i → (∀ v, ∀ e ∈ star g (some v), x i e ≠ c) ∨
        Connected (interior g r) (color (x i) c) := by
  letI : Nonempty V := ⟨r⟩
  unfold ColorRank
  rw [rank_iff_at_isolation_limit (g := interior g r)
    (S := fun j : I × Bool => color (x j.1) j.2) (p := fun j => p j.1) (t := 1/3)
    (fun j => hp j.1)
    (A := fun j => univ.filter fun v => ∀ e ∈ star g (some v), x j.1 e ≠ j.2)
    (fun j => incident_color g r (x j.1) j.2) (fun v => by simpa using hs v)]
  simp [Prod.forall,Finset.eq_univ_iff_forall]

#print axioms color_rank_on_terminals
#print axioms color_rank_at_limit
end
end RailBridge.Paired
