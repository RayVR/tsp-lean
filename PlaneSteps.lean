import LineTips
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Prod

/-!
# Integer heights on the two levels of a unit distance graph

For each nonzero shift draw a tip for all its translates.
The graph uses all pairs of points at Euclidean distance one.
At the base the unit slope condition has scale two.
-/

namespace RailBridge.UnitPlane
open Finset
noncomputable section

variable {m : ℕ} [NeZero m] {S : Finset (ZMod m)}

/-- For each shift use all translates of the same two unit steps. -/
def points (S : Finset (ZMod m)) : Finset (ℝ × ℝ) :=
  (univ : Finset (ZMod m)).image base ∪
    ((univ : Finset (ZMod m)) ×ˢ S.erase 0).image (fun p => tip p.1 (p.1 + p.2))

theorem mem_points (p : ℝ × ℝ) :
    p ∈ points S ↔ (∃ x : ZMod m, p = base x) ∨
      ∃ x : ZMod m, ∃ z ∈ S, z ≠ 0 ∧ p = tip x (x+z) := by
  simp only [points,mem_union,mem_image,mem_product,mem_erase,mem_univ,true_and,
    Prod.exists]
  constructor
  · rintro (⟨x,h⟩ | ⟨x,z,⟨hn,hz⟩,h⟩)
    · exact .inl ⟨x,h.symm⟩
    exact .inr ⟨x,z,hz,hn,h.symm⟩
  rintro (⟨x,h⟩ | ⟨x,z,hz,hn,h⟩)
  · exact .inl ⟨x,h.symm⟩
  exact .inr ⟨x,z,⟨hn,hz⟩,h.symm⟩

theorem base_mem (S : Finset (ZMod m)) (x : ZMod m) : base x ∈ points S :=
  (mem_points _).mpr (.inl ⟨x,rfl⟩)

/-- The graph includes all unit pairs of the set. Points outside
the set are isolated. -/
def graph (S : Finset (ZMod m)) : SimpleGraph (ℝ × ℝ) where
  Adj p q := p ∈ points S ∧ q ∈ points S ∧ square p q = 1
  symm p q h := ⟨h.2.1,h.1,(square_comm q p).trans h.2.2⟩
  loopless p h := by simpa [square] using h.2.2

theorem base_slope {F : ℝ × ℝ → ℤ} (h : ∀ p q, (graph S).Adj p q → F p ≤ F q + 1)
    (x : ZMod m) (z : ZMod m) (hz : z ∈ S) : F (base x) ≤ F (base (x+z)) + 2 := by
  by_cases he : z = 0
  · simp [he]
  have ht : tip x (x+z) ∈ points S := (mem_points _).mpr (.inr ⟨x,z,hz,he,rfl⟩)
  have h₁ := h (base x) _ ⟨base_mem _ _,ht,(base_tip _ _ _).mpr (.inl rfl)⟩
  have h₂ := h _ (base (x+z)) ⟨ht,base_mem _ _,
    (square_comm _ _).trans ((base_tip _ _ _).mpr (.inr rfl))⟩
  omega

/-- Double the base heights. A tip can take the sum of the two
heights at the ends of its shift. -/
theorem extend (f : ZMod m → ℤ) (hf : ∀ x, ∀ z ∈ S, f x ≤ f (x+z) + 1)
    (hr : ∀ x, ∀ z ∈ S, f (x+z) ≤ f x + 1) :
    ∃ F : ℝ × ℝ → ℤ, (∀ x, F (base x) = 2 * f x) ∧
      ∀ p q, (graph S).Adj p q → F p ≤ F q + 1 := by
  have hp (p : ℝ × ℝ) : ∃ a : ℤ, (∀ i, p = base i → a = 2 * f i) ∧
      ∀ i, (graph S).Adj (base i) p → 2 * f i ≤ a + 1 ∧ a ≤ 2 * f i + 1 := by
    by_cases hm : p ∈ points S
    · rcases (mem_points p).mp hm with ⟨x,rfl⟩ | ⟨x,z,hz,_,rfl⟩
      · refine ⟨2 * f x,fun i hi => by rw [base_injective hi],?_⟩
        exact fun i hi => False.elim ((base_short i x).ne hi.2.2)
      refine ⟨f x + f (x+z),fun i hi => False.elim (base_ne_tip i _ _ hi.symm),?_⟩
      intro i hi
      have hl := hf x z hz
      have hu := hr x z hz
      rcases (base_tip i x (x+z)).mp hi.2.2 with rfl | rfl <;> constructor <;> omega
    exact ⟨0,fun i hi => False.elim (hm (hi.symm ▸ base_mem _ _)),
      fun _ hi => False.elim (hm hi.2.1)⟩
  choose F hbase hedges using hp
  refine ⟨F,fun x => hbase _ x rfl,?_⟩
  intro p q h
  rcases (mem_points _).mp h.1 with ⟨x,rfl⟩ | ⟨x,z,_,_,rfl⟩
  · rw [hbase _ x rfl]
    exact (hedges _ _ h).1
  rcases (mem_points _).mp h.2.1 with ⟨y,rfl⟩ | ⟨y,w,_,_,rfl⟩
  · rw [hbase _ y rfl]
    exact (hedges _ _ h.symm).2
  exact ((tip_short _ _ _ _).ne h.2.2).elim

#print axioms base_slope
#print axioms extend

end
end RailBridge.UnitPlane
