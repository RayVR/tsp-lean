import SixBlocks.Branchings
import SixBlocks.Wiring

/-!
# Three connected choices at every tail

Orient the six links at each vertex with three incoming and three outgoing.
Three disjoint connected choices use one of the outgoing links each.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {a : V × Hub ≃ E × Bool} {g : E → V × V}

omit [DecidableEq E] in
theorem three_exits (ho : ∀ v, (univ.filter fun e => (baseSix a e).1 = v).card = 3)
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) (r : V) :
    Width (baseSix a) r univ 3 := by
  intro S hs hr
  let g := baseSix a
  let w (v : V) : ℕ := if v ∈ S then 1 else 0
  have ht : ∑ e, w (g e).1 = S.card * 3 := by
    rw [show (∑ e, w (g e).1) = (univ.filter fun e => (g e).1 ∈ S).card by rw [card_filter],
      ← sum_card_fiberwise_eq_card_filter]
    simp [g,ho]
  have hb : (∑ e, w (g e).1) + (∑ e, w (g e).2) = S.card * 6 := by
    rw [← sum_add_distrib,show (∑ e, (w (g e).1 + w (g e).2)) = ∑ i, ∑ _ : Hub, w i
      from ends_sum a (fun v => w v.1)]
    simp only [sum_const,card_univ,Hub,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
      smul_eq_mul,← mul_sum,show ∑ i, w i = S.card by simp [w]]
    exact Nat.mul_comm _ _
  let f v := decide (v ∈ S)
  obtain ⟨u,hu⟩ := hs
  have hw : 6 ≤ boundary g f := h6 _ ⟨u,r,by simp [f,hu,hr]⟩
  have h : 2 * (exits g univ S).card + ∑ e, w (g e).2 =
      (∑ e, w (g e).1) + boundary g f := by
    rw [exits,card_filter,mul_sum,boundary,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases h₁ : (g e).1 ∈ S <;> by_cases h₂ : (g e).2 ∈ S <;> simp [w,jump,f,h₁,h₂]
  change 3 ≤ (exits g univ S).card
  omega

theorem outgoing_sets [Nonempty V]
    (ho : ∀ v, (univ.filter fun e => (g e).1 = v).card = 3)
    (hw : ∀ r, Width g r univ 3) :
    ∃ W : Fin 3 → Finset E, (∀ i, Connected g (W i)) ∧
      (∀ e, (∑ j, if e ∈ W j then 1 else 0 : ℕ) ≤ 1) ∧
      ∀ e f, e ≠ f → (g e).1 = (g f).1 →
        ∃ i j, i ≠ j ∧ e ∈ W i ∧ f ∈ W j := by
  let r : V := Classical.choice inferInstance
  obtain ⟨W,hW,hd⟩ := choices_of_exits (hw r) (ho r).ge
  refine ⟨W,fun i => (hW i).2.1,?_,?_⟩
  · intro e
    rw [← card_filter,card_le_one]
    exact fun i hi j hj => hd i j e (mem_filter.mp hi).2 (mem_filter.mp hj).2
  intro e f hne hef
  let v := (g e).1
  choose b hb hv using fun i => (hW i).2.2 v
  have hin : Function.Injective b := by
    intro i j hij
    exact hd i j _ (hb i) (hij.symm ▸ hb j)
  have heq : univ.image b = univ.filter fun u => (g u).1 = v := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact mem_filter.mpr ⟨mem_univ _,hv i⟩
    rw [ho,card_image_of_injective _ hin,card_univ,Fintype.card_fin]
  have he : e ∈ univ.image b := heq.symm ▸ mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hf : f ∈ univ.image b := heq.symm ▸ mem_filter.mpr ⟨mem_univ _,hef.symm⟩
  obtain ⟨i,_,hi⟩ := mem_image.mp he
  obtain ⟨j,_,hj⟩ := mem_image.mp hf
  exact ⟨i,j,fun hij => hne (hi.symm.trans ((congrArg b hij).trans hj)),
    hi ▸ hb i,hj ▸ hb j⟩

#print axioms three_exits
#print axioms outgoing_sets

end
end RailBridge.SixBlock
