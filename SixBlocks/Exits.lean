import BridgeExchange
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# A free arc into the reached set

Grow a directed tree towards a root. Keep k free exits from each set
that omits the root. A minimum tight set gives the next arc.
-/

namespace RailBridge.SixBlock
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : E → V × V} {r : V} {k : ℕ} {A F : Finset E} {R S T : Finset V}

def exits (g : E → V × V) (F : Finset E) (S : Finset V) :=
  F.filter fun e => (g e).1 ∈ S ∧ (g e).2 ∉ S

def Width (g : E → V × V) (r : V) (F : Finset E) (k : ℕ) :=
  ∀ S : Finset V, S.Nonempty → r ∉ S → k ≤ (exits g F S).card

omit [Fintype V] [DecidableEq E] in
theorem exits_submod (g : E → V × V) (F : Finset E) (S T : Finset V) :
    (exits g F (S ∩ T)).card + (exits g F (S ∪ T)).card ≤
      (exits g F S).card + (exits g F T).card := by
  simp only [exits,card_filter,← sum_add_distrib,mem_inter,mem_union]
  refine sum_le_sum fun e _ => ?_
  by_cases hu : (g e).1 ∈ S <;> by_cases hv : (g e).1 ∈ T <;>
    by_cases hs : (g e).2 ∈ S <;> by_cases ht : (g e).2 ∈ T <;>
    simp [hu,hv,hs,ht]

omit [Fintype V] in
theorem Width.erase (hf : Width g r F k) {e : E}
    (h : ∀ S : Finset V, r ∉ S → e ∈ exits g F S → k ≠ (exits g F S).card) :
    Width g r (F.erase e) k := by
  intro S hs hr
  have he : exits g (F.erase e) S = (exits g F S).erase e := by
    ext u
    simp [exits,and_assoc]
  rw [he]
  have hl := hf S hs hr
  by_cases hmem : e ∈ exits g F S
  · rw [card_erase_of_mem hmem]
    have := h S hr hmem
    omega
  rwa [erase_eq_of_not_mem hmem]

omit [Fintype V] [DecidableEq E] in
theorem outside_exits (ha : Width g r A (k + 1)) (hr : r ∈ R)
    (hu : ∀ e ∈ A, (g e).1 ∉ R → e ∈ F) (hs : (S \ R).Nonempty) :
    k + 1 ≤ (exits g F (S \ R)).card := by
  refine (ha _ hs (by simp [hr])).trans (card_le_card ?_)
  intro e he
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hu e h₁ (mem_sdiff.mp h₂).2,h₂,h₃⟩

theorem reserve_arc (ha : Width g r A (k + 1)) (hr : r ∈ R)
    (hu : ∀ e ∈ A, (g e).1 ∉ R → e ∈ F)
    (hf : Width g r F k) (hne : R ≠ univ) :
    ∃ e ∈ F, (g e).1 ∉ R ∧ (g e).2 ∈ R ∧ Width g r (F.erase e) k := by
  let B := univ.filter fun S : Finset V =>
    (S \ R).Nonempty ∧ r ∉ S ∧ k = (exits g F S).card
  by_cases hb : B.Nonempty
  · obtain ⟨S,hS,hmin⟩ := exists_min_image B card hb
    obtain ⟨hn,hrs,hs⟩ := (mem_filter.mp hS).2
    have hnot : ¬ exits g F (S \ R) ⊆ exits g F S := by
      intro h
      have := (outside_exits ha hr hu hn).trans (card_le_card h)
      omega
    obtain ⟨e,he,he'⟩ := not_subset.mp hnot
    obtain ⟨hef,h₁,h₂⟩ := mem_filter.mp he
    obtain ⟨hes,her⟩ := mem_sdiff.mp h₁
    have hx : (g e).2 ∈ S := Classical.byContradiction fun h => he' (mem_filter.mpr ⟨hef,hes,h⟩)
    refine ⟨e,hef,her,Classical.byContradiction fun h => h₂ (mem_sdiff.mpr ⟨hx,h⟩),hf.erase ?_⟩
    intro T hrt het ht
    obtain ⟨_,het₁,het₂⟩ := mem_filter.mp het
    have hst : (g e).1 ∈ S ∩ T := mem_inter.mpr ⟨hes,het₁⟩
    have hi := hf _ ⟨_,hst⟩ (fun h => hrs (mem_inter.mp h).1)
    have h₃ := hf (S ∪ T) ⟨_,mem_union_left _ hes⟩ (by simp [hrs,hrt])
    have h₄ := exits_submod g F S T
    have hlt : S ∩ T ⊂ S := ⟨inter_subset_left,fun h => het₂ (mem_inter.mp (h hx)).2⟩
    exact not_le_of_gt (card_lt_card hlt) (hmin _ (mem_filter.mpr ⟨mem_univ _,
      ⟨_,mem_sdiff.mpr ⟨hst,her⟩⟩,fun h => hrs (mem_inter.mp h).1,by omega⟩))
  have hn : (univ \ R).Nonempty := sdiff_nonempty.mpr (fun h => hne (eq_univ_iff_forall.mpr
    (fun i => h (mem_univ i))))
  obtain ⟨e,he⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by omega) (outside_exits ha hr hu hn))
  obtain ⟨hef,h₁,h₂⟩ := mem_filter.mp he
  have her := (mem_sdiff.mp h₁).2
  refine ⟨e,hef,her,by simpa using h₂,hf.erase ?_⟩
  intro T hrt het ht
  exact hb ⟨T,mem_filter.mpr ⟨mem_univ _,
    ⟨_,mem_sdiff.mpr ⟨(mem_filter.mp het).2.1,her⟩⟩,hrt,ht⟩⟩

#print axioms reserve_arc

end
end RailBridge.SixBlock
