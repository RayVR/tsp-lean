import VisitClasses

/-!
# Three connections when one vertex has two visits

The two rows use disjoint arms. A third connection needs only
the ordinary vertices. Give that connection one temporary arm.
Count the labels that each row still has to connect.
-/

namespace CutParityLaw.Six
open Finset RailBridge RailBridge.Uniform
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Fin 4 → V} {x : V} {b : E → ℕ} {c : Fin 4 → ℕ}

variable [Fintype V] {A B : Finset E}

private theorem rank_misses (x : V) (g : E → V × V) (A : Finset E)
    (f : V → Fin 3 → V) (i : Fin 3)
    (ha : ∀ e ∈ A, f (g e).1 i = f (g e).2 i) :
    (univ.image fun v => f v i).card - 1 ≤
      ∑ q ∈ labels x f, misses A (arms g x (cell x f q)) := by
  let Q := (labels x f).filter fun q => Disjoint A (arms g x (cell x f q))
  have hs : (univ.image fun v => f v i) ⊆ insert (f x i) (Q.image fun q => q i) := by
    intro w hw
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    by_cases hv : f v i = f x i
    · exact mem_insert.mpr (Or.inl hv)
    have hvx : v ≠ x := fun h => hv (h ▸ rfl)
    apply mem_insert_of_mem
    refine mem_image.mpr ⟨f v,mem_filter.mpr ⟨mem_image_of_mem f (by simp [hvx]),?_⟩,rfl⟩
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he'
    have heq := (mem_cell.mp h₂).2
    apply hv
    rw [← heq]
    have hi := ha e he
    rcases (tip_edge h₁).2 with h'|h' <;> rw [h'] at hi
    · exact hi.symm
    exact hi
  have hb := (card_le_card hs).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_image_le 1))
  unfold misses
  rw [sum_boole,Nat.cast_id]
  change _ ≤ Q.card
  omega

omit [DecidableEq E] in
private theorem arm_rank (x : V) (g : E → V × V) (d : E) (hd : d ∈ border g {x})
    (f : V → Fin 3 → V) (i : Fin 3)
    (ha : f (g d).1 i = f (g d).2 i) :
    (univ.image fun v => f v i).card ≤ (labels x f).card := by
  apply le_trans _ (card_image_le (s := labels x f) (f := fun q => q i))
  apply card_le_card
  intro w hw
  obtain ⟨v,_,rfl⟩ := mem_image.mp hw
  by_cases he : v = x
  · subst v
    obtain ⟨hu,hg⟩ := tip_edge hd
    refine mem_image.mpr ⟨f (tip g x d),mem_image_of_mem f (by simp [hu]),?_⟩
    rcases hg with h|h <;> rw [h] at ha
    · exact ha.symm
    exact ha
  exact mem_image.mpr ⟨f v,mem_image_of_mem f (by simp [he]),rfl⟩

/-- Columns with an end at the repeated vertex have no paid capacity. -/
theorem visit_rank (h : ∀ e ∈ border g {x}, b e = 1)
    (hx : loadCut g a b c {x} = 4) (hc : ∑ j, c j = 6)
    {d : E} (hd : d ∈ border g {x})
    (hs : ∀ S : Finset V, S.Nonempty → x ∉ S →
        2 + 2 * ((arms g x S).card + misses A (arms g x S) + misses B (arms g x S)) ≤
          loadCut g a b c S)
    (P : Finset E) (t : Fin 3 → V → V)
    (hf : ∀ i e, e ∈ ![{d},A,B] i ∨ e ∉ P → t i (g e).1 = t i (g e).2) :
    (∑ i, ((univ.image (t i)).card - 1)) ≤
      ∑ e ∈ P, if e ∈ border g {x} then 0 else b e := by
  let f (v : V) (i : Fin 3) := t i v
  have h₀ := arm_rank x g d hd f 0 (hf 0 d (Or.inl (mem_singleton_self d)))
  have h₁ := rank_misses x g A f 1 (fun e he => hf 1 e (Or.inl he))
  have h₂ := rank_misses x g B f 2 (fun e he => hf 2 e (Or.inl he))
  have ht := cell_cuts h hx hc f P (fun e he => funext fun i => hf i e (Or.inr he))
  have hcell (q) (hq : q ∈ labels x f) :
      2 + 2 * ((arms g x (cell x f q)).card +
        misses A (arms g x (cell x f q)) + misses B (arms g x (cell x f q))) ≤
      loadCut g a b c (cell x f q) := by
    obtain ⟨v,hv,hv'⟩ := mem_image.mp hq
    exact hs _ ⟨v,mem_cell.mpr ⟨(mem_erase.mp hv).1,hv'⟩⟩ (by simp)
  have hbound := (sum_le_sum hcell).trans ht
  simp only [sum_add_distrib,sum_const,smul_eq_mul,Nat.cast_id,← mul_sum,sum_arms] at hbound
  have hn : 0 < (univ.image fun v => f v 0).card :=
    card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ x)⟩
  rw [Fin.sum_univ_three]
  change (univ.image fun v => f v 0).card - 1 + ((univ.image fun v => f v 1).card - 1) +
    ((univ.image fun v => f v 2).card - 1) ≤ _
  omega

#print axioms visit_rank

end
end CutParityLaw.Six
