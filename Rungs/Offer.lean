import Rungs.Collect
import Rungs.Save

/-!
# A cubic block with a choice at each pair of rails
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}
    {O P : Finset E} {b : E → Bool} {f : City V → Bool}

def adjustment (r : Use → ℝ) := 2 * r none - r (some 0) - r (some 1)

def rowCost (g : E → V × V) (M P : Finset E) (c : V → ℝ) (r : E → Use → ℝ)
    (e : E) (a : Bool) :=
  localSum g M P c e a + r e (state M e a)

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem pair_cost (c : V → ℝ) (r : E → Use → ℝ) (e : E) :
    3 * (rowCost g M P c r e false + rowCost g M P c r e true) =
      2 * (∑ s, r e s) - adjustment (r e) +
      if e ∈ M then 3 * (rungs g c e + adjustment (r e)) else 0 := by
  rw [Fintype.sum_option,layers]
  by_cases he : e ∈ M <;> by_cases hi : e ∈ P <;>
    simp [rowCost,state,localSum,he,hi,rungs,bit,adjustment] <;> ring

omit [DecidableEq V] in
theorem sum_costs (hm : Perfect g M) (hl : ∀ e, (g e).1 ≠ (g e).2) (P : Finset E)
    (c : V → ℝ) (r : E → Use → ℝ)
    (hM : 3 * (∑ e ∈ M, adjustment (r e)) ≤ ∑ e, adjustment (r e)) :
    3 * (∑ e, (rowCost g M P c r e false + rowCost g M P c r e true)) ≤
      target (fun _ => 3) c + 2 * allowanceSum r := by
  have hs : (∑ e ∈ M, rungs g c e) = ∑ x, c x := by
    rw [← sum_coe_sort M]
    exact hm.sum hl _
  rw [mul_sum]
  simp_rw [pair_cost]
  rw [sum_add_distrib,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,
    univ_inter,← mul_sum,← mul_sum,sum_add_distrib,hs]
  simp only [target,Nat.cast_ofNat,← mul_sum,allowanceSum]
  linarith

theorem position (hg : Core g) (v : V) (hm : Perfect g M)
    (t : E → 𝔽) (d : Option E)
    (hu : ∀ i, some i = d → UniformOn g (endsOf g i)ᶜ) :
    ∃ P, Safe g M ∅ P ∧ imbalance t M P = 0 ∧
      ∀ i ∈ M, some i = d → UniformOn g (endsOf g i)ᶜ ∧ P ⊆ {i} := by
  by_cases he : ∃ i ∈ M, some i = d
  · obtain ⟨i,hi,rfl⟩ := he
    obtain ⟨P,hp,hz,hP⟩ := balance_at g t hi (hu _ rfl)
    exact ⟨P,hp,hz,fun j _ hj => ⟨hu _ hj,(Option.some.inj hj).symm ▸ hP⟩⟩
  obtain ⟨P,hp,hz⟩ := safe_choice hg hm v t (empty_subset _)
  exact ⟨P,hp,hz,fun i hi heq => False.elim (he ⟨i,hi,heq⟩)⟩

/-- Each rail occurs twice in three choices. A rung occurs half the time.
One specified opening has an internal connection even before the rails are added. -/
theorem core_flexible (hg : Core g) (v : V)
    (hu : ∀ i, UniformOn g (endsOf g i)ᶜ) :
    Flexible rung (fun _ => 3) (pins g) := by
  intro t d c r
  obtain ⟨M,hm,hM⟩ := hg.matching (fun i => adjustment (r i))
  obtain ⟨P,hs,hz,hd⟩ := position hg v hm t d (fun i _ => hu i)
  obtain ⟨b,hb,hw⟩ := switch_rows hg (rows g t M ∅ P) (pair_parity hg hm t ∅ P)
    (fun z => (side_parity g t M ∅ P z).trans hz) switch (rowCost g M P c r)
  obtain ⟨x,hx⟩ := collect hg.loopless hm P b
  refine ⟨x,_,hx.realizes hg hm hs hd hb,?_⟩
  have h := sum_costs hm hg.loopless P c r hM
  simp only [rowCost,sum_add_distrib] at hw h
  rw [bill,hx.sum hg.loopless hm,fee]
  linarith

theorem three_flexible (hg : Core g) (v : V)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f) :
    Flexible rung (fun _ => 3) (pins g) := core_flexible hg v (keep_two hg hc)

#print axioms core_flexible
#print axioms three_flexible

end
end RailBridge.Rungs
