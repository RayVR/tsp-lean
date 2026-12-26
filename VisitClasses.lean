import VisitSplit

/-!
# Count the arms on a common partition

Give each ordinary vertex one label for each of three rows.
Vertices with the same three labels form a cell. Each internal
edge between cells can pay for two contributions to their cuts.
-/

namespace CutParityLaw.Six
open Finset RailBridge RailBridge.Uniform
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Fin 4 → V} {x : V} {b : E → ℕ} {c : Fin 4 → ℕ}

variable [Fintype V] {U : Type} [DecidableEq U]

def labels (x : V) (f : V → U) : Finset U := (univ.erase x).image f

def cell (x : V) (f : V → U) (q : U) : Finset V :=
  (univ.erase x).filter fun v => f v = q

@[simp] theorem mem_cell {v : V} {f : V → U} {q : U} :
    v ∈ cell x f q ↔ v ≠ x ∧ f v = q := by simp [cell]

theorem cell_size (x : V) (f : V → U) (v : V) (w : ℕ) :
    (∑ q ∈ labels x f, if v ∈ cell x f q then w else 0) +
      (if v = x then w else 0) = w := by
  by_cases h : v = x
  · simp [h]
  have hv : f v ∈ labels x f := mem_image_of_mem f (by simp [h])
  simp [h,hv]

omit [DecidableEq E] in
theorem sum_arms (g : E → V × V) (x : V) (f : V → U) :
    (∑ q ∈ labels x f, (arms g x (cell x f q)).card) = (border g {x}).card := by
  simp only [arms,card_filter]
  rw [sum_comm,show (border g {x}).card = ∑ _ ∈ border g {x}, 1 by simp]
  apply sum_congr rfl
  intro e he
  simpa [(tip_edge he).1] using cell_size x f (tip g x e) 1

private theorem cell_edge (h : ∀ e ∈ border g {x}, b e = 1) (f : V → U)
    (P : Finset E) (hf : ∀ e ∉ P, f (g e).1 = f (g e).2) (e : E) :
    (∑ q ∈ labels x f, if e ∈ border g (cell x f q) then b e else 0) ≤
      2 * (if e ∈ P then if e ∈ border g {x} then 0 else b e else 0) +
      (if e ∈ border g {x} then 1 else 0) := by
  by_cases he : e ∈ border g {x}
  · have hv : f (tip g x e) ∈ labels x f := mem_image_of_mem f (by simp [(tip_edge he).1])
    obtain ⟨ht,hg|hg⟩ := tip_edge he <;> simp [he,h _ he,hg,ht,hv]
  have he' : (g e).1 = x ↔ (g e).2 = x := by simpa using he
  by_cases hp : e ∈ P
  · have hl := cell_size x f (g e).1 (b e)
    have hr := cell_size x f (g e).2 (b e)
    have hi : (∑ q ∈ labels x f, if e ∈ border g (cell x f q) then b e else 0) ≤
        (∑ q ∈ labels x f, if (g e).1 ∈ cell x f q then b e else 0) +
          ∑ q ∈ labels x f, if (g e).2 ∈ cell x f q then b e else 0 := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro q _
      simp only [mem_border]
      by_cases h₁ : (g e).1 ∈ cell x f q <;> by_cases h₂ : (g e).2 ∈ cell x f q <;> simp [h₁,h₂]
    rw [if_pos hp,if_neg he,if_neg he]
    omega
  simp [hf e hp,he',hp]

theorem cell_cuts (h : ∀ e ∈ border g {x}, b e = 1)
    (hx : loadCut g a b c {x} = 4) (hc : ∑ j, c j = 6)
    (f : V → U) (P : Finset E) (hf : ∀ e ∉ P, f (g e).1 = f (g e).2) :
    (∑ q ∈ labels x f, loadCut g a b c (cell x f q)) ≤
      2 * (∑ e ∈ P, if e ∈ border g {x} then 0 else b e) + 2 * (border g {x}).card + 2 := by
  have hi := sum_le_sum (s := univ) fun e _ => cell_edge h f P hf e
  rw [sum_comm,sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id] at hi
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter] at hi
  have hp := sum_congr (rfl : (univ : Finset (Fin 4)) = univ) (fun j _ => cell_size x f (a j) (c j))
  rw [sum_add_distrib,sum_comm,hc] at hp
  have hcut : (border g {x}).card + (∑ j, if a j = x then c j else 0) = 4 := by
    unfold loadCut at hx
    rw [sum_congr rfl h] at hx
    simpa using hx
  unfold loadCut
  rw [sum_add_distrib]
  omega

#print axioms cell_cuts

end
end CutParityLaw.Six
