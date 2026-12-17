import PathSADrop

/-!
The removal of a fixed edge gives the same path matrix at all feasible levels.
-/

namespace PathSystems
open Finset StandardSA

variable {V : Type} [Fintype V] [LinearOrder V]

omit [Fintype V] in
private theorem drop_projection (e : Edge V) {y z : Finset (Edge V) → ℝ}
    (h : projection y = projection z) : projection (drop e y) = projection (drop e z) := by
  have hs (a : Edge V) : y {a} = z {a} := by
    have he := congrFun (congrFun h a.1.1) a.1.2
    simpa only [projection,value,dif_pos a.2,LiteralLifting.eval,insert_empty_eq] using he
  funext i j
  simp only [projection,value,LiteralLifting.eval,insert_empty_eq,drop,hs]

/-- The decrease in cost is the same for all projections. -/
theorem path_matrix {d : ℕ} (e : Edge V) {m : Finset (V × V) → ℝ}
    (ha : LiftedSubtour.Signed d m) (he : m {e.1} = 1)
    (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u) :
    ∃ x : V → V → ℝ,
      objective c x = objective c (fun u v => m {(u,v)}) - c e.1.1 e.1.2 ∧
      (∀ t, t ≤ d → ∃ y, SA e t y ∧ projection y = x) ∧
      (∀ k : ℕ, 1 ≤ k → SubtourSquares.SubtourSOS k m →
        ∀ r, 1 ≤ r → r ≤ k+1 → ∃ y, SOS e r y ∧ projection y = x) := by
  have hed (t : ℕ) : ofOrdered t m {e} = 1 := by
    rw [ofOrdered, if_pos (by simp)]
    simpa [ordered] using he
  have heq : projection (ofOrdered d m) = fun u v => m {(u,v)} :=
    funext fun i => funext (projection_ofOrdered ha i)
  refine ⟨projection (drop e (ofOrdered d m)),?_,?_,?_⟩
  · rw [drop_value e c hs (hed d),heq]
  · intro t ht
    have hat := ha.mono ht
    refine ⟨_,sa_drop e (of_signed hat) (hed t),drop_projection e ?_⟩
    rw [heq]
    exact funext fun i => funext (projection_ofOrdered hat i)
  · intro k hk hq r hr hb
    have hy := StandardSOS.of_subtourSOS hk hr hb hq
    have h₁ : StandardSOS.ofOrdered r m {e} = 1 := by
      have h := (StandardSOS.projection_ofOrdered hr hq e.1.1 e.1.2).trans he
      simpa only [projection,value,dif_pos e.2,LiteralLifting.eval,insert_empty_eq] using h
    have hfix := FullOrder.fixed_full hr hy.psd (h₁.trans hy.normalized.symm)
    refine ⟨_,sos_drop hr e hy hfix,drop_projection e ?_⟩
    rw [heq]
    exact funext fun i => funext (StandardSOS.projection_ofOrdered hr hq i)

#print axioms path_matrix

end PathSystems
