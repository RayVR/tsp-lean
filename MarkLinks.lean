import PaidPath
import SwitchSigns

/-!
# A link between the halves of each positive mark

Split exactly the vertices that have a positive coefficient. A link
connects the two halves. An even set in this graph projects to an
even change of colors. The links specify which positive pairs change.
-/

namespace RailBridge.Paired
open Finset CycleMidpoint Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {C : V → (E → Bool) → ℝ}

namespace PairCharges
variable (P : PairCharges g u C) (m : V → Fin 3)

/-- A link at a vertex with a positive mark joins its two halves.
Only links at positive marks enter the forest test. -/
def links : E ⊕ V → (V × Bool) × (V × Bool)
  | .inl d => P.split m (univ.filter fun t => P.a t (m t) ≤ 0) d
  | .inr v => ((v,false),(v,true))

variable {A : Finset (E ⊕ V)}

theorem links_star {v : V} (hv : 0 < P.a v (m v)) :
    star (P.links m) (v,true) =
      {Sum.inr v,Sum.inl (P.d v 0),Sum.inl (P.d v (m v).succ)} := by
  have he := P.split_star (m := m) (v := v)
    (B := univ.filter fun t => P.a t (m t) ≤ 0) (by simpa using hv)
  ext d
  cases d with
  | inl d =>
    simpa [star,links] using Finset.ext_iff.mp he d
  | inr t => simp [star,links]

/-- Project an even set. A positive mark changes if and only if
the set contains its link. -/
theorem project_links (ha : EvenState (P.links m) A) :
    let Y := fun d => decide (Sum.inl d ∈ A)
    Parity g Y ∧ ∀ t, 0 < P.a t (m t) →
      (Y (P.d t 0) ≠ Y (P.d t (m t).succ) ↔ Sum.inr t ∈ A) := by
  intro Y
  have he : EvenState g (color Y true) := by
    intro b
    have hh := ha (b ∘ Prod.fst)
    rw [← univ_inter A,← sum_ite_mem,Fintype.sum_sum_type] at hh
    simpa [color,sum_filter,Y,links,split,CharTwo.add_self_eq_zero] using hh
  refine ⟨fun t => ?_,fun t ht => ?_⟩
  · have hh := degree_even he t
    rw [inter_comm,← filter_mem_eq_inter,card_filter] at hh
    convert hh using 1
    refine sum_congr rfl fun d _ => ?_
    cases h : Y d <;> simp [color,h]
  have hh := degree_even ha (t,true)
  rw [P.links_star m ht,inter_comm,← filter_mem_eq_inter,card_filter,sum_insert (by simp),
    sum_pair (Sum.inl_injective.ne ((P.inj t).ne (Fin.succ_ne_zero _).symm))] at hh
  unfold Y
  split_ifs at hh <;> simp_all [Nat.even_iff]

end PairCharges

/-- Each edge of D is a bridge after the addition of D to F.
Each such addition must decrease the component count. -/
theorem bridge_count {F D : Finset E} (hb : ∀ e ∈ D, ¬ Spans g (F ∪ D.erase e) {e}) :
    D.card + (clusters g (F ∪ D) univ).parts.card ≤ (clusters g F univ).parts.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D he ih =>
    have h' (d) (hd : d ∈ D) : ¬ Spans g (F ∪ D.erase d) {d} := by
      intro h
      apply hb d (mem_insert_of_mem hd)
      exact fun b hs => h b (fun f hf => hs _ (union_subset_union (Subset.refl F)
        (erase_subset_erase d (subset_insert e D)) hf))
    have hn := hb e (mem_insert_self _ _)
    rw [erase_insert he] at hn
    have hh : (clusters g (insert e (F ∪ D)) univ).parts.card <
        (clusters g (F ∪ D) univ).parts.card := by
      refine join_edge (mem_inside.mpr ⟨mem_univ _, mem_univ _⟩) fun h => hn ?_
      have hm : (g e).2 ∈ (clusters g (F ∪ D) univ).part (g e).1 := by
        rw [h]
        exact (clusters _ _ _).mem_part (mem_univ _)
      intro b ha f hf
      rw [mem_singleton.mp hf]
      exact (mem_part.mp hm).2.2 b (fun d hd => ha d (mem_inter.mp hd).1)
    rw [card_insert_of_not_mem he,union_insert]
    have hle := ih h'
    omega

#print axioms PairCharges.project_links
#print axioms bridge_count

end
end RailBridge.Paired
