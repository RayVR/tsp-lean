import StableTrees.Shore
import FactorSwaps.Sides
import CycleMidpoint.Minority

/-!
# Degrees at the ends of the connectors

Distinct connectors have disjoint endpoint sets. No residual edge
joins two endpoints, even if they come from the same connector.
-/

namespace RailBridge.StableTrees
open Finset
noncomputable section

open Uniform Paired CycleMidpoint
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r K L : ℕ} {e f : E} {A S : Finset E} {U W : Finset V}

open FactorBridges
variable [Fintype V] {C D : Finset V}

omit [Fintype V] in
theorem Apart.matching (hs : Apart g r S) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    ∀ v, (S ∩ star g v).card ≤ 1 := by
  intro v
  refine card_le_one_iff.mpr fun {a b} ha hb => ?_
  obtain ⟨ha,ha'⟩ := mem_inter.mp ha
  obtain ⟨hb,hb'⟩ := mem_inter.mp hb
  exact by_contra fun hn => disjoint_left.mp (hs a ha b hb hn)
    (meet_zone hl ha' r) (meet_zone hl hb' r)

omit [Fintype V] in
theorem Apart.induced (hs : Apart g r S) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : 1 ≤ r) (ht : FactorSwap.Girth g 4) :
    inside g (vertices g S) ⊆ S := by
  intro e he
  obtain ⟨ha,hb⟩ := mem_inside.mp he
  obtain ⟨a,ha⟩ := (vertex_iff hl).mp ha
  obtain ⟨b,hb⟩ := (vertex_iff hl).mp hb
  obtain ⟨ha,ha'⟩ := mem_inter.mp ha
  obtain ⟨hb,hb'⟩ := mem_inter.mp hb
  have hx : e ∈ ball g r a :=
    nested hl hr (reach hl (meet_zone hl ha' 0) (star_left hl e))
  have hab : b = a := by_contra fun hn => disjoint_left.mp (hs b hb a ha hn)
    (meet_zone hl hb' r) (ends_mem hx).2
  subst b
  let P : Finset V := {(g a).1,(g a).2}
  have hp : P.card = 2 := by simp [P,hl a]
  have hh : (inside g P).card ≤ 1 := by
    have := ht P (card_pos.mp (by omega)) (by omega)
    omega
  have he' : e ∈ inside g P := by
    obtain (h|h) := (star_iff hl).mp ha' <;>
      obtain (k|k) := (star_iff hl).mp hb' <;> simp [P,← h,← k]
  have h := card_le_one_iff.mp hh he' (show a ∈ inside g P by simp [P])
  exact h.symm ▸ ha

theorem residual_core (hs : Apart g r S) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : 1 ≤ r) (ht : FactorSwap.Girth g 4) (hS : S ⊆ Aᶜ) :
    ∀ e, (graph g (leftOver A S) e).1 ∈ (vertices g S)ᶜ ∨
      (graph g (leftOver A S) e).2 ∈ (vertices g S)ᶜ := by
  rintro ⟨e,i⟩
  simp only [graph,mem_compl]
  by_contra! h
  have he := hs.induced hl hr ht (mem_inside.mpr h : e ∈ inside g (vertices g S))
  simpa [leftOver,he,mem_compl.mp (hS he)] using i.isLt

omit [Fintype V] in
theorem tip_degree (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : Apart g r S) (ha : ∀ v, (A ∩ star g v).card = 2) (hS : S ⊆ Aᶜ)
    {v : V} (hv : v ∈ vertices g S) :
    (border (graph g (leftOver A S)) {v}).card = 4 := by
  have hh := edges_left g hS {v}
  have h₁ := card_pos.mpr ((vertex_iff hl).mp hv)
  have h₂ := hs.matching hl v
  rw [one_border g,hg.degree,other_factor hg ha] at hh
  omega

omit [Fintype V] in
theorem tip_bound (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : Apart g r S) (ha : ∀ v, (A ∩ star g v).card = 2) (hS : S ⊆ Aᶜ)
    (hp : U ⊆ vertices g S) :
    (border (graph g (leftOver A S)) U).card ≤ 4 * U.card := by
  let H := graph g (leftOver A S)
  have h := shore_degrees (g := H) (fun e => hl e.1) univ U
  simp only [univ_inter,← one_border] at h
  have hd : (∑ v ∈ U, (border H {v}).card) = ∑ _v ∈ U, 4 :=
    sum_congr rfl (fun _ hv => tip_degree hg hl hs ha hS (hp hv))
  rw [hd,sum_const,smul_eq_mul,mul_comm] at h
  change (border H U).card ≤ _
  omega

omit [Fintype V] in
theorem closed_on (hs : Apart g r S) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {T : Finset E} (ht : T ⊆ S) (he : e ∈ S) :
    (g e).1 ∈ vertices g T ↔ (g e).2 ∈ vertices g T := by
  have h {v} (hv : v ∈ vertices g T) (h : e ∈ star g v) : e ∈ T := by
    obtain ⟨f,hf⟩ := (vertex_iff hl).mp hv
    obtain ⟨hf,hf'⟩ := mem_inter.mp hf
    have heq := card_le_one_iff.mp (hs.matching hl v)
      (mem_inter.mpr ⟨ht hf,hf'⟩) (mem_inter.mpr ⟨he,h⟩)
    exact heq ▸ hf
  exact ⟨fun hv => (ends_mem (h hv (star_left hl _))).2,
    fun hv => (ends_mem (h hv (star_right hl _))).1⟩

#print axioms residual_core

end
end RailBridge.StableTrees
