import EvenPairing
import ReserveParity

/-!
# Separate the two visits at one vertex

Two arms of a four-edge star must go to different rows if they
end in the same tight shore. Uncrossing makes these pairs disjoint.
The argument also permits one arm to end at the exterior root.
-/

namespace CutParityLaw.Six
open Finset RailBridge RailBridge.Uniform
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Fin 4 → V} {x : V} {b : E → ℕ} {c : Fin 4 → ℕ}

/-- Cut of the remaining multigraph. Each pin contributes at its internal end. -/
def loadCut (g : E → V × V) (a : Fin 4 → V) (b : E → ℕ) (c : Fin 4 → ℕ)
    (S : Finset V) : ℕ :=
  (∑ e ∈ border g S, b e) + ∑ j, if a j ∈ S then c j else 0

/-- Arms from the repeated vertex to a set of other vertices. -/
def arms (g : E → V × V) (x : V) (S : Finset V) : Finset E :=
  (border g {x}).filter fun e => tip g x e ∈ S

omit [DecidableEq E] in
theorem loadCut_eq (g : E → V × V) (a : Fin 4 → V) (b : E → ℕ) (c : Fin 4 → ℕ)
    (S : Finset V) :
    loadCut g a b c S = crossing g b (fun v => decide (v ∈ S)) +
      ∑ j, if a j ∈ S then c j else 0 := by
  simp [loadCut,border,crossing,sum_filter]

omit [DecidableEq E] in
private theorem loadCut_submod (g : E → V × V) (a : Fin 4 → V) (b : E → ℕ)
    (c : Fin 4 → ℕ) (S T : Finset V) :
    loadCut g a b c (S ∩ T) + loadCut g a b c (S ∪ T) ≤
      loadCut g a b c S + loadCut g a b c T := by
  simp only [loadCut,border,sum_filter]
  rw [add_add_add_comm,add_add_add_comm (∑ e, if ¬ ((g e).1 ∈ S ↔ (g e).2 ∈ S) then b e else 0)]
  apply add_le_add
  · rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro e _
    by_cases s₁ : (g e).1 ∈ S <;> by_cases s₂ : (g e).2 ∈ S <;>
      by_cases t₁ : (g e).1 ∈ T <;> by_cases t₂ : (g e).2 ∈ T <;> simp [s₁,s₂,t₁,t₂]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases s : a j ∈ S <;> by_cases t : a j ∈ T <;> simp [s,t]

theorem loadCut_insert (h : ∀ e ∈ border g {x}, b e = 1) (a : Fin 4 → V) (c : Fin 4 → ℕ)
    {S : Finset V} (hx : x ∉ S) :
    loadCut g a b c (insert x S) + 2 * (arms g x S).card =
      loadCut g a b c S + loadCut g a b c {x} := by
  have hcount : (arms g x S).card =
      ∑ e, if e ∈ border g {x} ∧ tip g x e ∈ S then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    congr 1; ext; simp [arms]
  simp only [loadCut,border,sum_filter]
  rw [hcount,add_right_comm,add_add_add_comm (∑ e, if ¬ ((g e).1 ∈ S ↔ (g e).2 ∈ S) then b e else 0)]
  congr 1
  · rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ border g {x}
    · rw [h e he]
      obtain ⟨hne,he'|he'⟩ := tip_edge he <;> by_cases ht : tip g x e ∈ S <;>
        simp [he,he',hx,hne,ht]
    have heq : (g e).1 = x ↔ (g e).2 = x := by simpa using he
    by_cases hu : (g e).1 = x
    · simp [he,hu,heq.mp hu]
    simp [he,hu,mt heq.mpr hu]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases he : a j = x <;> simp [he,hx]

#print axioms loadCut_insert


/-- All nonexceptional cuts have six or more copies. -/
def Away (g : E → V × V) (a : Fin 4 → V) (b : E → ℕ) (c : Fin 4 → ℕ) (x : V) : Prop :=
  ∀ S : Finset V, (∃ v ∈ S, v ≠ x) → 6 ≤ loadCut g a b c S

/-- A pair of arms that a cut of size six would lose if they had one color. -/
def BlockedPair (g : E → V × V) (a : Fin 4 → V) (b : E → ℕ)
    (c : Fin 4 → ℕ) (x : V) (D : Finset E) : Prop :=
  D.card = 2 ∧ ∃ S : Finset V, x ∉ S ∧ loadCut g a b c S = 6 ∧ arms g x S = D

omit [DecidableEq E] in
theorem arms_nonempty {S : Finset V} (h : (arms g x S).Nonempty) :
    ∃ v ∈ S, v ≠ x := by
  obtain ⟨e,he⟩ := h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he
  exact ⟨_,h₂,(tip_edge h₁).1⟩

theorem BlockedPair.disjoint (h : ∀ e ∈ border g {x}, b e = 1)
    (hx : loadCut g a b c {x} = 4) (hc : Away g a b c x)
    {D F : Finset E} (hd : BlockedPair g a b c x D)
    (hf : BlockedPair g a b c x F) (hne : D ≠ F) : Disjoint D F := by
  obtain ⟨hd,S,hS,hs,rfl⟩ := hd
  obtain ⟨hf,T,hT,ht,rfl⟩ := hf
  apply disjoint_left.mpr
  intro e he he'
  have hi : (arms g x (S ∩ T)).Nonempty :=
    ⟨e,mem_filter.mpr ⟨(mem_filter.mp he).1,mem_inter.mpr
      ⟨(mem_filter.mp he).2,(mem_filter.mp he').2⟩⟩⟩
  have hu : arms g x (S ∪ T) = arms g x S ∪ arms g x T := by
    ext; simp [arms]; tauto
  have hn : 3 ≤ (arms g x (S ∪ T)).card := by
    rw [hu]
    by_contra! h₂
    apply hne
    have heq := eq_of_subset_of_card_le
      (subset_union_left : arms g x S ⊆ arms g x S ∪ arms g x T) (by omega)
    exact heq.trans (eq_of_subset_of_card_le subset_union_right (by omega)).symm
  have h₁ := hc _ (arms_nonempty hi)
  obtain ⟨u,hu',hux⟩ := arms_nonempty (card_pos.mp (show 0 < (arms g x (S ∪ T)).card by omega))
  have h₂ := hc (insert x (S ∪ T)) ⟨u,mem_insert_of_mem hu',hux⟩
  have h₃ := loadCut_insert h a c (show x ∉ S ∪ T by simp [hS,hT])
  have h₄ := loadCut_submod g a b c S T
  omega

#print axioms BlockedPair.disjoint

end
end CutParityLaw.Six
