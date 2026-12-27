import LinkCuts.Groups

/-!
# An even extension inside a connected shore

Identify all outside vertices. The prescribed links form an even
set at the new vertex. Internal edges can correct all other parities.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

omit [Fintype V] in
theorem Separated.join (hs : Separated g S) : Joins g univ S := by
  intro v hv u hu f hf
  by_contra hn
  let A := S.filter fun x => f x = f v
  have he : A ≠ S := by
    intro h
    exact hn (mem_filter.mp (h.symm ▸ hu : u ∈ A)).2.symm
  obtain ⟨e,he⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3)
    (hs.three (filter_subset _ _) ⟨v,by simp [A,hv]⟩ he))
  obtain ⟨hi,hb⟩ := mem_inter.mp he
  obtain ⟨ha,hc⟩ := mem_inside.mp hi
  exact mem_border.mp hb (by simp [A,ha,hc,hf e (mem_inter.mpr ⟨mem_univ _,hi⟩)])

theorem inside_parity {R : Finset E} (hj : Joins g univ S)
    (hr : R ⊆ border g S) (he : Even R.card) :
    ∃ Y, R ⊆ Y ∧ Y ⊆ R ∪ inside g S ∧ ∀ v ∈ S, Even (star g v ∩ Y).card := by
  let f (v) := if v ∈ S then some v else none
  let G := Prod.map f f ∘ g
  have hd : Disjoint R (inside g S) := by
    refine disjoint_left.mpr fun e h h' => mem_border.mp (hr h) ?_
    exact iff_of_true (mem_inside.mp h').1 (mem_inside.mp h').2
  have hh (U : Finset (Option V)) (hu : inside g S ∩ border G U = ∅) :
      Even (R ∩ border G U).card := by
    let F := fun v => decide (f v ∈ U)
    have hf (e) (h : e ∈ univ ∩ inside g S) : F (g e).1 = F (g e).2 := by
      have hn : e ∉ border G U := fun he =>
        (disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr hu)) (mem_inter.mp h).2 he
      simpa [F,G] using (not_not.mp (mt mem_border.mpr hn))
    let c := ∃ v ∈ S, some v ∈ U
    have hc (v) (hv : v ∈ S) : some v ∈ U ↔ c := by
      refine ⟨fun h => ⟨v,hv,h⟩,?_⟩
      rintro ⟨u,hu,ha⟩
      have hp := hj v hv u hu F hf
      simpa [F,f,hv,hu,ha] using hp
    have ht (e) (h : e ∈ R) : e ∈ border G U ↔ ¬(c ↔ none ∈ U) := by
      have ht := mem_border.mp (hr h)
      by_cases h₁ : (g e).1 ∈ S <;> by_cases h₂ : (g e).2 ∈ S <;>
        simp [h₁,h₂] at ht
      · simp [mem_border,G,f,h₁,h₂,hc _ h₁]
      simp [mem_border,G,f,h₁,h₂,hc _ h₂,iff_comm]
    by_cases ha : c ↔ none ∈ U
    · have hw : Disjoint R (border G U) := disjoint_left.mpr fun e h h' => (ht e h).mp h' ha
      rw [disjoint_iff_inter_eq_empty.mp hw,card_empty]
      exact Even.zero
    rwa [inter_eq_left.mpr (show R ⊆ border G U from fun e h => (ht e h).mpr ha)]
  obtain ⟨Y,hy,hs,hm⟩ := free_correction R (inside g S) hd hh
  refine ⟨Y,hy,hs,fun v hv => ?_⟩
  have hw (x) : f x = some v ↔ x = v := by
    by_cases ha : x = v <;> simp [f,ha,hv]
  rw [show star g v = border G {some v} by
    ext e
    simp [Paired.star,mem_border,G,hw],inter_comm]
  exact even_inter_border hm _

#print axioms inside_parity

end
end RailBridge.SixBlock
