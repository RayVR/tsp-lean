import RegularMatching
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.EquivFin

/-!
# Distinct labels in two partitions

An edge is in at most one set of each family. Complete the two
partitions to a regular bipartite multigraph. Each perfect matching
gives one label.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {I J K E : Type} {k : ℕ}

/-- Match two lists of distinct elements by a permutation. -/
theorem match_labels [Finite K] {f g : I → K}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ p : Equiv.Perm K, ∀ i, p (f i) = g i := by
  classical
  let e := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  refine ⟨e.extendSubtype,fun i => ?_⟩
  rw [e.extendSubtype_apply_of_mem _ ⟨i,rfl⟩]
  simp [e,Equiv.ofInjective_symm_apply]

variable [DecidableEq E] {A : I → Finset E} {B : J → Finset E}

private theorem positions (hk : 0 < k) (ha : ∀ i, (A i).card ≤ k)
    (hd : ∀ i j, ∀ e ∈ A i, e ∈ A j → i = j) :
    ∃ f : E → Finset E × Fin k, Function.Injective f ∧
      ∀ i, ∀ e ∈ A i, (f e).1 = A i := by
  classical
  let s (e : E) : Finset E := if h : ∃ i, e ∈ A i then A h.choose else {e}
  have hs (i) (e) (he : e ∈ A i) : s e = A i := by
    have h : ∃ i, e ∈ A i := ⟨i,he⟩
    rw [show s e = A h.choose from dif_pos h, hd _ i _ h.choose_spec he]
  have hx (e) : e ∈ s e ∧ (s e).card ≤ k := by
    unfold s
    split
    · next h => exact ⟨h.choose_spec,ha _⟩
    simpa using hk
  have aux (S : Finset E) : ∃ z : E → Fin k, S.card ≤ k → Set.InjOn z S := by
    by_cases h : S.card ≤ k
    · obtain ⟨z⟩ : Nonempty (↥S ↪ Fin k) :=
        Function.Embedding.nonempty_of_card_le (by simpa using h)
      refine ⟨fun e => if he : e ∈ S then z ⟨e,he⟩ else ⟨0,hk⟩,?_⟩
      intro _ e he f hf hh
      change e ∈ S at he
      change f ∈ S at hf
      simp only [dif_pos he,dif_pos hf] at hh
      exact congrArg Subtype.val (z.injective hh)
    exact ⟨fun _ => ⟨0,hk⟩,fun h' => (h h').elim⟩
  choose z hz using aux
  refine ⟨fun e => (s e,z (s e) e),?_,hs⟩
  intro e f h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  rw [← h₁] at h₂
  exact hz _ (hx e).2 (hx e).1 (h₁.symm ▸ (hx f).1 : f ∈ s e) h₂

/-- A common labeling separates all members of two families. Sets
in one family must be disjoint. The two families can overlap. -/
theorem two_families [Fintype E] (hk : 0 < k)
    (ha : ∀ i, (A i).card ≤ k) (hb : ∀ j, (B j).card ≤ k)
    (hd : ∀ i j, ∀ e ∈ A i, e ∈ A j → i = j)
    (he : ∀ i j, ∀ e ∈ B i, e ∈ B j → i = j) :
    ∃ c : E → Fin k, (∀ i, Set.InjOn c (A i)) ∧ ∀ j, Set.InjOn c (B j) := by
  obtain ⟨f,hf,hl⟩ := positions hk ha hd
  obtain ⟨g,hg,hr⟩ := positions hk hb he
  obtain ⟨p,hp⟩ := match_labels hf hg
  let l : Finset E × Fin k → Finset E := Prod.fst
  have h (i) : (univ.filter fun x => l x = i).card = k := by
    rw [card_filter,Fintype.sum_prod_type]
    rw [sum_comm]
    simp [l]
  have h' (i) : (univ.filter fun x => l (p x) = i).card = k := by
    rw [card_filter,Equiv.sum_comp p (fun x => if l x = i then 1 else 0),← card_filter,h]
  obtain ⟨c,h₁,h₂⟩ := CutParityLaw.regular_coloring k l (l ∘ p) h h'
  refine ⟨c ∘ f,?_,?_⟩
  · intro i e u v w h
    exact hf ((h₁ (A i) (c (f v))).unique ⟨hl _ _ u,h⟩ ⟨hl _ _ w,rfl⟩)
  intro i e u v w h
  have hh (e) (he : e ∈ B i) : (l ∘ p) (f e) = B i := by
    rw [Function.comp_apply,hp]
    exact hr _ _ he
  exact hf ((h₂ (B i) (c (f v))).unique ⟨hh _ u,h⟩ ⟨hh _ w,rfl⟩)

#print axioms two_families

end
end RailBridge.Precolor
