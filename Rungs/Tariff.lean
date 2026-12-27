import Rungs.Ports

/-!
# A common boundary response at the joint price
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

/-- Charge the least price for each possible response on the left.
An unavailable response costs more than any saving on the right. -/
theorem match_price {X Y S : Type} [Fintype X] [Fintype Y]
    (P : X → Prop) (Q : Y → Prop) (a : X → S) (b : Y → S) (u : X → ℝ) (v : Y → ℝ)
    (h : ∀ r : S → ℝ, ∃ x y, P x ∧ Q y ∧ u x + v y + r (b y) ≤ r (a x)) :
    ∃ x y, P x ∧ Q y ∧ a x = b y ∧ u x + v y ≤ 0 := by
  classical
  obtain ⟨low,hl⟩ := (Set.finite_range v).bddBelow
  have minPrice (s : S) : ∃ p : ℝ, (∀ x, P x → a x = s → p ≤ u x) ∧
      (p ≤ -low → ∃ x, P x ∧ a x = s ∧ u x = p) := by
    let A := univ.filter fun x => P x ∧ a x = s
    by_cases he : A.Nonempty
    · obtain ⟨x,hx,hmin⟩ := exists_min_image A u he
      obtain ⟨hp,ha⟩ := (mem_filter.mp hx).2
      exact ⟨u x,fun z hz hs => hmin z (mem_filter.mpr ⟨mem_univ _,hz,hs⟩),
        fun _ => ⟨x,hp,ha,rfl⟩⟩
    exact ⟨1-low,fun x hx hs => False.elim (he ⟨x,mem_filter.mpr ⟨mem_univ _,hx,hs⟩⟩),
      fun hbad => by linarith⟩
  choose r hr hm using minPrice
  obtain ⟨x,y,hx,hy,hxy⟩ := h r
  have h1 := hr _ x hx rfl
  have h2 : low ≤ v y := hl (Set.mem_range_self y)
  obtain ⟨z,hz,hb,hu⟩ := hm (b y) (by linarith)
  exact ⟨z,y,hz,hy,hb,by linarith⟩

#print axioms match_price

end
end RailBridge.Rungs
