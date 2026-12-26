import CapPairFold
import FlowRank

/-!
# Side colors for three walks

Each nonzero color omits one row. A side of color zero has
two uses together in a chosen row. Translation preserves each
port difference. On a short word a color has at most two sides.
-/

namespace RailBridge.CapWord.Klein
open Finset Binary

/-- The three rows correspond to the three nonzero elements. -/
def color : Fin 3 → Tint := ![(1,0), (0,1), (1,1)]

theorem color_ne : ∀ r, color r ≠ 0 := by decide

theorem color_inj : Function.Injective color := by
  intro i j
  exact (show ∀ i j, color i = color j → i = j by decide) i j

theorem all_colors : ∀ a : Tint, a = 0 ∨ ∃ r, color r = a := by decide

theorem twice : ∀ a : Tint, a + a = 0 := by decide

theorem complete : ∀ r s t : Fin 3, r ≠ s → r ≠ t → s ≠ t → color r + color s = color t := by
  decide

theorem third : ∀ r t : Fin 3, r ≠ t → ∃ s, s ≠ r ∧ s ≠ t := by decide

theorem one_of : ∀ r t s : Fin 3, r ≠ t → s ≠ r → s ≠ t → ∀ a, a = r ∨ a = t ∨ a = s := by
  decide

/-- The side count for the color c and the choice b of the doubled row. -/
def useSide (c : Tint) (b r : Fin 3) : ℕ :=
  if c = 0 then (if r = b then 2 else 0) else if c = color r then 0 else 1

theorem side_total (c : Tint) (b : Fin 3) : ∑ r, useSide c b r = 2 := by
  exact (show ∀ c b, ∑ r, useSide c b r = 2 by decide) c b

theorem use_le (c : Tint) (b r : Fin 3) : useSide c b r ≤ 2 := by
  unfold useSide
  split_ifs <;> decide

theorem add_cancel (a b : Tint) : a + b + b = a := by rw [add_assoc,twice,add_zero]

theorem clear (a b : Tint) : a + b = 0 ↔ a = b :=
  ⟨fun h => by rw [← add_cancel a b,h,zero_add], by rintro rfl; exact twice _⟩

theorem side_zero (a t : Tint) (b r : Fin 3) :
    useSide (a + t) b r = 0 ↔ a = color r + t ∨ a = t ∧ r ≠ b := by
  have he : a + t = color r ↔ a = color r + t := by
    rw [← add_left_inj t,add_cancel]
  simp only [useSide,clear,he]
  have hn : color r + t ≠ t := by simpa using color_ne r
  split_ifs <;> simp_all

variable {V I : Type} [Fintype I] {U : Word I V} {x : I → Tint}

def sides (x : I → Tint) (c : Tint) : Finset I := univ.filter fun i => x i = c

@[simp] theorem mem_sides {i : I} {c : Tint} : i ∈ sides x c ↔ x i = c := by simp [sides]

theorem at_most_two (hn : Fintype.card I ≤ 5)
    (hx : ∀ i, x i ≠ x (U.next i)) (c : Tint) : (sides x c).card ≤ 2 := by
  classical
  let S := sides x c
  have hd : Disjoint S (S.image U.next) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨j,hj₀,rfl⟩ := mem_image.mp hj
    exact hx j ((mem_sides.mp hj₀).trans (mem_sides.mp hi).symm)
  have h := card_le_univ (S ∪ S.image U.next)
  rw [card_union_of_disjoint hd,card_image_of_injective _ U.next.injective] at h
  change S.card ≤ 2
  omega

/-- An absent color can serve as zero. Otherwise put the most
frequent color at zero. Each remaining color then occurs once. -/
theorem normalize (hn : Fintype.card I ≤ 5) (hx : ∀ i, x i ≠ x (U.next i)) :
    ∃ t : Tint, let y := fun i => x i + t
               ((∀ i, y i ≠ 0) ∧ (∀ r, (sides y (color r)).card ≤ 2) ∧
                 ∃ w, (sides y (color w)).card ≤ 1) ∨
               ∀ r, (sides y (color r)).card ≤ 1 := by
  classical
  have bound (y : I → Tint) : (sides y 0).card + (sides y (color 0)).card +
      (sides y (color 1)).card + (sides y (color 2)).card ≤ 5 := by
    have hu : ({color 2, color 1, color 0, 0} : Finset Tint) = univ := by decide
    have h : (∑ a : Tint, (sides y a).card) = Fintype.card I := by
      calc
        _ = (univ.filter fun i => y i ∈ (univ : Finset Tint)).card :=
          sum_card_fiberwise_eq_card_filter _ _ _
        _ = _ := by simp
    rw [← hu, sum_insert (by decide),sum_insert (by decide),
      sum_insert (by decide),sum_singleton] at h
    omega
  by_cases h : ∃ a, ∀ i, x i ≠ a
  · obtain ⟨a,ha⟩ := h
    let y := fun i => x i + a
    have ne (i) : y i ≠ y (U.next i) := by simpa [y] using hx i
    refine ⟨a, Or.inl ⟨fun i he => ha i ((clear _ _).mp he),
      fun r => at_most_two hn ne _,?_⟩⟩
    change ∃ w, (sides y (color w)).card ≤ 1
    by_cases h₀ : (sides y (color 0)).card ≤ 1
    · exact ⟨0,h₀⟩
    by_cases h₁ : (sides y (color 1)).card ≤ 1
    · exact ⟨1,h₁⟩
    have := bound y
    exact ⟨2,by omega⟩
  push_neg at h
  obtain ⟨t,_,ht⟩ := exists_max_image (univ : Finset Tint) (fun a => (sides x a).card)
    univ_nonempty
  let y := fun i => x i + t
  have zm : sides y 0 = sides x t := by ext; simp [y,clear]
  have pos (r) : 0 < (sides y (color r)).card := by
    obtain ⟨i,hi⟩ := h (color r + t)
    exact card_pos.mpr ⟨i, mem_sides.mpr (by simp only [y,hi,add_cancel])⟩
  have big (r) : (sides y (color r)).card ≤ (sides y 0).card := by
    have he : sides y (color r) = sides x (color r + t) := by
      ext
      simp only [mem_sides,y]
      rw [← add_left_inj t,add_cancel]
    rw [he,zm]
    exact ht _ (mem_univ _)
  refine ⟨t, Or.inr ?_⟩
  intro r
  change (sides y (color r)).card ≤ 1
  have := bound y
  have := pos 0
  have := pos 1
  have := pos 2
  have hm := big r
  rcases (show ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 by decide) r with rfl | rfl | rfl <;> omega

end RailBridge.CapWord.Klein
