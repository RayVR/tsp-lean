import PairFrequencies
import TwoShoreRank

/-!
# Even changes with specified edge probabilities after root deletion

A simple atom retains at least three edges on each cut of the
interior. A distribution on even changes can use each interior edge
with probability one third or two thirds, as specified for that edge.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V}

theorem interior_changes (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card (Option V)) (o : V) (F : Finset E) :
    ∃ (J : Type) (_ : Fintype J) (q : J → ℝ) (Y : J → Finset E), q ∈ stdSimplex ℝ J ∧
      (∀ j, EvenState g (Y j) ∧ Disjoint (Y j) (star g none)) ∧
      ∀ e ∉ star g none, (∑ j, if e ∈ Y j then q j else 0) =
        if e ∈ F then 2/3 else 1/3 := by
  let A := (star g none)ᶜ
  let G (e : A) := interior g o e.val
  have hi (e : A) : (G e).1 ≠ (G e).2 := by
    have he := mem_compl.mp e.property
    have h := hl e.val
    rcases ha : g e.val with ⟨_|a,_|b⟩ <;> simp [star,ha,G,interior] at he h ⊢
    exact h
  have hc (f) (hf : PathSubtour.Nonconstant f) : 3 ≤ boundary G f := by
    obtain ⟨u,v,hv⟩ := hf
    let U := univ.filter fun z => f z = f u
    have hu : U.Nonempty := ⟨u,by simp [U]⟩
    have hv' : Uᶜ.Nonempty := ⟨v,by simp [U,Ne.symm hv]⟩
    refine (interior_three hg h6 (h6.simple hg hn) o U hu hv').trans_eq ?_
    have he : border (interior g o) U ⊆ A := by
      intro d hd
      apply mem_compl.mpr
      rcases h : g d with ⟨_|a,_|b⟩ <;> simp [star,h,border,interior] at hd ⊢
    rw [boundary,show (∑ e : A, jump (f (G e).1) (f (G e).2)) =
        ∑ d ∈ A, jump (f (interior g o d).1) (f (interior g o d).2) from
      sum_coe_sort A (fun d => jump (f (interior g o d).1) (f (interior g o d).2))]
    rw [← inter_eq_left.mpr he,inter_comm,border,← filter_mem_eq_inter]
    rw [card_filter]
    refine sum_congr rfl fun e _ => ?_
    cases ha : f (interior g o e).1 <;> cases h : f (interior g o e).2 <;>
      cases hz : f u <;> simp [U,ha,h,hz,jump]
  let b (e : A) : ℕ := if e.val ∈ F then 2 else 1
  obtain ⟨n,hn',D,hD,hb⟩ := parity_counts hi hc ∅ (by simp) b (by
    intro e
    unfold b
    split <;> simp)
  let Y (j) := (D j).image (fun e => e.val)
  have hnR : (0:ℝ) < n := by exact_mod_cast hn'
  refine ⟨Fin (3*n), inferInstance, fun _ => 1 / (3*n),Y,⟨fun _ => by positivity,?_⟩,?_,?_⟩
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
  · intro j
    constructor
    · intro f
      rw [show Y j = _ from rfl,sum_image (Subtype.val_injective.injOn)]
      refine Eq.trans ?_ ((hD j (f ∘ some)).trans (sum_empty))
      refine sum_congr rfl fun e _ => ?_
      have he := mem_compl.mp e.property
      have h := hl e.val
      rcases ha : g e.val with ⟨_|a,_|b⟩ <;>
        simp [star,ha,G,interior] at he h ⊢
    exact disjoint_left.mpr fun _ he h' => by
      obtain ⟨e,_,rfl⟩ := mem_image.mp he
      exact mem_compl.mp e.property h'
  intro e he
  let d : A := ⟨e,mem_compl.mpr he⟩
  have hd (j) : e ∈ Y j ↔ d ∈ D j := by
    change d.val ∈ (D j).image Subtype.val ↔ _
    simp only [mem_image,Subtype.val_inj,exists_eq_right]
  have hh := hb d
  rw [← card_filter] at hh
  simp only [hd,← sum_filter,sum_const,hh,nsmul_eq_mul]
  push_cast
  by_cases hm : e ∈ F <;> simp [b,d,hm] <;> field_simp
  ring

#print axioms interior_changes

end
end RailBridge.Paired
