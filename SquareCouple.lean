import SquareStates

/-!
# Permutations of the members of a list

Each of two marks has three options with the same frequency.
The option with no doubled end occurs at the same indices at the two marks.
A permutation can align the two choices.
A second permutation can change the two bits at the same time.
-/

namespace SquareAxes

open Finset

noncomputable section

variable {J : Type} [Fintype J]

private theorem permute {A : Type} [DecidableEq A] (f g : J → A)
    (h : ∀ z, (univ.filter fun j => f j = z).card = (univ.filter fun j => g j = z).card) :
    ∃ σ : Equiv.Perm J, ∀ j, g (σ j) = f j := by
  have he (z : A) : Fintype.card {j // f j = z} = Fintype.card {j // g j = z} := by
    simpa only [Fintype.card_subtype] using h z
  let e := fun z => Fintype.equivOfCardEq (he z)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

variable {m r s : J → Bool}

private theorem histogram (hm : 3 * (∑ j, bit (m j)) = Fintype.card J)
    (hr : 3 * (∑ j, bit (r j)) = Fintype.card J)
    (h : ∀ j, m j = true → r j = false) (a b : Bool) :
    3 * (univ.filter fun j => (m j,r j) = (a,b)).card =
      if a && b then 0 else Fintype.card J := by
  let w := fun j => if (m j,r j) = (false,false) then 1 else 0
  have ht : (∑ j, w j) + (∑ j, bit (m j)) + (∑ j, bit (r j)) = Fintype.card J := by
    rw [← sum_add_distrib,← sum_add_distrib]
    have hx (j) : w j + bit (m j) + bit (r j) = 1 := by
      cases he : m j
      · cases hf : r j <;> simp [w,bit,he,hf]
      · simp [w,bit,he,h j he]
    simp [hx]
  rw [card_filter]
  cases a <;> cases b
  · change 3 * (∑ j, w j) = Fintype.card J
    omega
  · rw [← hr]
    congr 1
    apply sum_congr rfl
    intro j _
    cases he : m j
    · simp [bit]
    · simp [bit,h j he]
  · rw [← hm]
    congr 1
    apply sum_congr rfl
    intro j _
    cases he : m j
    · simp [bit]
    · simp [bit,h j he]
  · have hz (j) : (m j,r j) ≠ (true,true) := by
      intro hc
      have hh := h j (Prod.mk.inj hc).1
      simp [hh] at hc
    simp only [hz,↓reduceIte,Bool.and_self,sum_const_zero,mul_zero]

theorem align (hm : 3 * (∑ j, bit (m j)) = Fintype.card J)
    (hr : 3 * (∑ j, bit (r j)) = Fintype.card J)
    (hs : 3 * (∑ j, bit (s j)) = Fintype.card J)
    (ha : ∀ j, m j = true → r j = false) (hb : ∀ j, m j = true → s j = false) :
    ∃ σ : Equiv.Perm J, ∀ j, m (σ j) = m j ∧ r (σ j) = s j := by
  obtain ⟨σ,hσ⟩ := permute (fun j => (m j,s j)) (fun j => (m j,r j)) (by
    rintro ⟨a,b⟩
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      ((histogram hm hs hb a b).trans (histogram hm hr ha a b).symm))
  exact ⟨σ,fun j => Prod.mk.inj (hσ j)⟩

private theorem cells (hm : 3 * (∑ j, bit (m j)) = Fintype.card J)
    (hr : 3 * (∑ j, bit (r j)) = Fintype.card J)
    (hs : 3 * (∑ j, bit (s j)) = Fintype.card J)
    (ha : ∀ j, m j = true → r j = false) (hb : ∀ j, m j = true → s j = false)
    (a b : Bool) :
    (univ.filter fun j => (m j,r j,s j) = (false,!a,!b)).card =
    (univ.filter fun j => (m j,r j,s j) = (false,a,b)).card := by
  let t (x y : Bool) := (univ.filter fun j => (m j,r j,s j) = (false,x,y)).card
  have hl (x) : 3 * (t x false + t x true) = Fintype.card J := by
    have ht : t x false + t x true = (univ.filter fun j => (m j,r j) = (false,x)).card := by
      simp only [t,card_filter,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      cases s j <;> simp
    exact (congrArg (3 * ·) ht).trans (histogram hm hr ha false x)
  have hu (y) : 3 * (t false y + t true y) = Fintype.card J := by
    have ht : t false y + t true y = (univ.filter fun j => (m j,s j) = (false,y)).card := by
      simp only [t,card_filter,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      cases r j <;> simp
    exact (congrArg (3 * ·) ht).trans (histogram hm hs hb false y)
  have h1 := hl false
  have h2 := hu true
  have h3 := hu false
  change t (!a) (!b) = t a b
  cases a <;> cases b <;> simp only [Bool.not_true,Bool.not_false] <;> omega

theorem reverse_pair (hm : 3 * (∑ j, bit (m j)) = Fintype.card J)
    (hr : 3 * (∑ j, bit (r j)) = Fintype.card J)
    (hs : 3 * (∑ j, bit (s j)) = Fintype.card J)
    (ha : ∀ j, m j = true → r j = false) (hb : ∀ j, m j = true → s j = false) :
    ∃ σ : Equiv.Perm J, ∀ j, m (σ j) = m j ∧
      (m j = false → r (σ j) = !r j ∧ s (σ j) = !s j) := by
  let f (j) := (m j, if m j then (r j,s j) else (!r j,!s j))
  let g (j) := (m j,r j,s j)
  obtain ⟨σ,hσ⟩ := permute f g (by
    rintro ⟨t,a,b⟩
    cases t
    · refine Eq.trans ?_ (cells hm hr hs ha hb a b)
      congr 1
      ext j
      cases hj : m j <;> simp [f,hj]
    · congr 1
      ext j
      cases hj : m j <;> simp [f,g,hj])
  refine ⟨σ,fun j => ⟨(Prod.mk.inj (hσ j)).1,fun hj => ?_⟩⟩
  exact Prod.mk.inj (show (r (σ j),s (σ j)) = (!r j,!s j) by
    simpa [f,g,hj] using (Prod.mk.inj (hσ j)).2)

#print axioms align
#print axioms reverse_pair

end
end SquareAxes
