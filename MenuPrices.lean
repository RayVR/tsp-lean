import CostCoupling

/-!
# State minima and prices on compatible actions

A shift of all prices on one side and the opposite shift on the other
preserve the total if the masses agree.
-/

namespace RailBridge.Interface
open Finset
open scoped Matrix
noncomputable section

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    {p : I → ℝ} {q : J → ℝ} {l : X → I} {r : Y → J} {R : X → Y → Prop}
    {a : X → ℝ} {b : Y → ℝ} {B : ℝ}

open Classical

omit [Fintype I] in
private theorem fiber (hl : Function.Surjective l) (i : I) :
    (univ.filter fun x => l x = i).Nonempty := by
  obtain ⟨x,hx⟩ := hl i
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩

/-- The minimum price among the actions at a given state. -/
def menu (hl : Function.Surjective l) (a : X → ℝ) (i : I) : ℝ :=
  (univ.filter fun x => l x = i).inf' (fiber hl i) a

omit [Fintype I] in
theorem menu_le (hl : Function.Surjective l) (a : X → ℝ) (x : X) :
    menu hl a (l x) ≤ a x :=
  inf'_le a (show x ∈ univ.filter (fun y => l y = l x) by simp)

omit [Fintype I] in
theorem menu_eq (hl : Function.Surjective l) (a : X → ℝ) (i : I) :
    ∃ x, l x = i ∧ menu hl a i = a x := by
  obtain ⟨x,hx,h⟩ := exists_mem_eq_inf' (fiber hl i) a
  exact ⟨x,(mem_filter.mp hx).2,h⟩

omit [Fintype I] in
theorem le_menu (hl : Function.Surjective l) {u : I → ℝ} (hu : ∀ x, u (l x) ≤ a x) (i : I) :
    u i ≤ menu hl a i := by
  obtain ⟨x,rfl,he⟩ := menu_eq hl a i
  exact (hu x).trans_eq he.symm

theorem Pays.menus {c : X → Y → ℝ} (h : Pays p q l r R c B)
    (hl : Function.Surjective l) (hr : Function.Surjective r)
    (hab : ∀ x y, R x y → a x + b y ≤ c x y) :
    mean p q (menu hl a) (menu hr b) ≤ B := by
  apply h.bound
  exact fun x y hxy => (add_le_add (menu_le hl a x) (menu_le hr b y)).trans (hab x y hxy)

omit [Fintype X] [Fintype Y] in
theorem mean_shift (he : ∑ i, p i = ∑ j, q j) (u : I → ℝ) (v : J → ℝ) (t : ℝ) :
    mean p q (fun i => u i - t) (fun j => v j + t) = mean p q u v := by
  simp only [mean,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,he]
  ring

theorem mean_le_menus (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hl : Function.Surjective l) (hr : Function.Surjective r)
    {u : I → ℝ} {v : J → ℝ} (hu : ∀ x, u (l x) ≤ a x) (hv : ∀ y, v (r y) ≤ b y) :
    mean p q u v ≤ mean p q (menu hl a) (menu hr b) :=
  add_le_add (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (le_menu hl hu i) (hp i)))
    (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (le_menu hr hv j) (hq j)))

#print axioms Pays.menus
#print axioms mean_le_menus

end
end RailBridge.Interface
