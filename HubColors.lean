import HubSteps

/-!
# The two classes after three changes of lane

A function that is constant along the cycles has two possible values.
The pair of special lanes has one value. The center and all the other
lanes have the other value.
-/

namespace RailBridge.Lanes
open Finset Equiv Equiv.Perm
noncomputable section
local notation "𝔽" => ZMod 2

variable {K A : Type} [DecidableEq K] [Fintype K] {i j k : K} {f : Option K → A}

omit [Fintype K] in
private theorem swap_keeps {x y : Option K} (h : f x = f y) (w : Option K) :
    f (swap x y w) = f w := by
  rw [swap_apply_def]
  split
  · next he => rw [he,h]
  split
  · next he => rw [he,h]
  rfl

theorem hub_colors (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hf : ∀ w, f (finish i k (hub i k (hub i j w))) = f w) :
    (∀ w, f (hub i k (hub i j w)) = f w) ∧
    (∀ w, f w = if w = some i ∨ w = some k then f (some i) else f none) ∧
    (∀ w, f ((hub i j)⁻¹ w) = if w = none ∨ w = some k then f (some i) else f none) := by
  have hx := hf (some i)
  rw [hub_start hij,hub_center hik,finish_fixes (by simp)] at hx
  have hy := hf (some j)
  rw [hub_end,hub_start hik,finish_fixes (by simp)] at hy
  have hs (w : Option K) : f (hub i k (hub i j w)) = f w := by
    rw [← mul_apply,two_hubs hij hik hjk,mul_apply,swap_keeps hx.symm,swap_keeps hy]
  have ht (w : Option K) : f (finish i k w) = f w := by
    obtain ⟨v,rfl⟩ := (hub i k * hub i j).surjective w
    rw [mul_apply,hf,hs]
  have he (w : Option K) (hw : w ∈ outside i k) : f w = f none := by
    have hj : some j ∈ outside i k := by simp [hij.symm,hjk]
    obtain ⟨n,_,rfl⟩ := (finish_cycle i k).exists_pow_eq hj hw
    have hu (m : ℕ) : f ((finish i k ^ m) (some j)) = f none := by
      induction m with
      | zero => exact hy.symm
      | succ m ih => rw [pow_succ',mul_apply,ht,ih]
    exact hu n
  have ha (w : Option K) :
      f w = if w = some i ∨ w = some k then f (some i) else f none := by
    split
    · next hh =>
      rcases hh with rfl|rfl
      · rfl
      exact hx
    next hh =>
      by_cases hn : w = none
      · rw [hn]
      exact he w (mem_outside.mpr ⟨fun hw => hh (.inr hw),fun hw => hh (.inl hw),hn⟩)
  refine ⟨hs,ha,fun w => ?_⟩
  rw [ha]
  have hu (v : Option K) : (hub i j)⁻¹ w = v ↔ w = hub i j v := (hub i j).symm_apply_eq
  simp only [hu,hub_start hij,hub_other hik.symm hjk.symm]

#print axioms hub_colors

end
end RailBridge.Lanes
