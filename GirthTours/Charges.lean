import GirthTours.Endpoints

/-!
# Costs of large and small components in the same row

Select a largest component. Each other component has
enough exits or contains the ends of a specified edge.
-/

namespace RailBridge.GirthTours
open Finset Uniform FactorSwap
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {A U : Finset V} {d L r K : ℕ}

open scoped Classical

variable {R P X : Finset E} {b m t : ℕ}

theorem sparse_exits
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hb : ∀ v, (R ∩ border g {v}).card ≤ b)
    (hg : Girth (fun e : {e // e ∉ R} => g e) m) (hm : 3 ≤ m) (hbd : b ≤ d)
    (ht : 2*t + 2*m + m*b ≤ 2*d*m) (hr : 2*r < m)
    (hk : K * (2*t) ≤ (d-b) ^ r + 2 * (∑ j ∈ range r, (d-b) ^ j))
    (hx : Layers.Expands g K)
    (A : Finset V) (ha : m ≤ A.card) (hc : m ≤ Aᶜ.card) :
    2*t ≤ (border g A).card := by
  let f (v) := decide (v ∈ A)
  have he : boundary g f = (border g A).card := by
    rw [boundary,border,card_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h₁ : (g e).1 ∈ A <;> by_cases h₂ : (g e).2 ∈ A <;> simp [jump,f,h₁,h₂]
  by_contra! h
  obtain ⟨i,hi⟩ := short_side_of_bound (by omega : 0 < m) hx hk
    (fun _ => sparse_width hl hd hb hg hm hbd ht hr) f (he.trans_lt h)
  cases i
  · have hs : (univ.filter fun v => f v = false) = Aᶜ := by ext; simp [f]
    rw [hs] at hi
    omega
  · have hs : (univ.filter fun v => f v = true) = A := by ext; simp [f]
    rw [hs] at hi
    omega

theorem sparse_row [Nonempty V]
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hb : ∀ v, (R ∩ border g {v}).card ≤ b)
    (hg : Girth (fun e : {e // e ∉ R} => g e) m) (hmd : m + b ≤ d+2)
    (hw : ∀ A : Finset V, m ≤ A.card → m ≤ Aᶜ.card → 2*t ≤ (border g A).card)
    (hall : Connected g univ) (hX : Two g X) (P : Finset E) :
    2*t * repairRank g X P ≤ 2 * (P \ X).card + t * (∑ v ∈ (univ.filter fun v => d ≤ (P ∩ border g {v}).card), (X ∩ (R ∩ border g {v})).card) := by
  obtain ⟨f,hf,he⟩ := repair_rank_labels hall X P
  by_cases h : (univ.image f).card ≤ 1
  · rw [show repairRank g X P = 0 by omega,mul_zero]; exact Nat.zero_le _
  let C (i : V) := univ.filter fun v => f v = i
  obtain ⟨o,_,ho⟩ := exists_max_image univ (fun v => (C (f v)).card) univ_nonempty
  let a (v : V) := t * (if d ≤ (P ∩ border g {v}).card then (X ∩ (R ∩ border g {v})).card else 0) + (if v = o then 2*t else 0)
  have ha : (∑ v, a v) = t * (∑ v ∈ (univ.filter fun v => d ≤ (P ∩ border g {v}).card), (X ∩ (R ∩ border g {v})).card) + 2*t := by
    simp only [a,sum_add_distrib,← mul_sum,sum_filter,sum_ite_eq',mem_univ,if_true]
  have hc (i) (hi : i ∈ univ.image f) (_ : ∃ v, f v ≠ i) :
      2*t ≤ (univ.filter fun e =>
        decide (f (g e).1 = i) ≠ decide (f (g e).2 = i)).card + ∑ v ∈ C i, a v := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    let U := C (f x)
    have hu : U.Nonempty := ⟨x,by simp [U,C]⟩
    have heq : (univ.filter fun e =>
        decide (f (g e).1 = f x) ≠ decide (f (g e).2 = f x)) = border g U := by
      ext e
      by_cases h₁ : f (g e).1 = f x <;> by_cases h₂ : f (g e).2 = f x <;>
        simp [U,C,h₁,h₂]
    rw [heq]
    by_cases hov : o ∈ U
    · have ha' := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hov
      have hh : 2*t ≤ a o := by simp [a]
      exact le_trans (hh.trans ha') (Nat.le_add_left _ _)
    by_cases hm : m ≤ U.card
    · have hsub : C (f o) ⊆ Uᶜ := by
        intro v hv
        apply mem_compl.mpr
        intro hv'
        exact hov (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.symm.trans
          (mem_filter.mp hv').2⟩)
      have hs := (ho x (mem_univ _)).trans (card_le_card hsub)
      exact (hw U hm (hm.trans hs)).trans (Nat.le_add_right _ _)
    have hp : border g U ⊆ P := by
      intro e he'
      by_contra hn
      exact mem_border.mp he' (by simp [U,C,hf e (.inr hn)])
    have hc' : Closed g X U := fun e he' => by simp [U,C,hf e (.inl he')]
    have h1 := small_charge hl hd hb hg hmd hu (lt_of_not_ge hm) hp hX hc'
    have h2 := Nat.mul_le_mul_left t h1
    rw [mul_comm t 2,mul_sum] at h2
    have h3 : 2*t ≤ ∑ v ∈ U, a v := h2.trans
      (sum_le_sum fun v _ => Nat.le_add_right _ _)
    exact h3.trans (Nat.le_add_left _ _)
  have hs := partition_edges g f (2*t) a hc (by omega)
  have hbnd : (univ.filter fun e => f (g e).1 ≠ f (g e).2) ⊆ P \ X := by
    intro e hh
    have hn := (mem_filter.mp hh).2
    exact mem_sdiff.mpr ⟨of_not_not fun he' => hn (hf e (.inr he')),fun he' => hn (hf e (.inl he'))⟩
  have hh := card_le_card hbnd
  rw [ha] at hs
  rw [← he,Nat.mul_sub,mul_one]
  omega

#print axioms sparse_exits
#print axioms sparse_row

end
end RailBridge.GirthTours
