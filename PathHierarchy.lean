import PathDelete
import PathSigned
import PathValues
import SquareRelabel

/-!
Removal of a fixed edge preserves the order of the cycle witness.
The two path endpoints are the two vertices of that edge.
-/

namespace PathSystems
open Finset StandardSA

variable {V W : Type} [Fintype V] [LinearOrder V] [Fintype W] [DecidableEq W]
  {d : ℕ}

/-- All orders keep the same objective after removal of a fixed edge. -/
theorem exact_of_squares (hd : 1 ≤ d) (e : Edge V) {m : Finset (V × V) → ℝ}
    (hm : SubtourSquares.SubtourSOS d m) (hf : m {e.1} = 1)
    (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u)
    (hc : ∀ u v, u ≠ v → 1 ≤ c u v)
    (hv : objective c (fun u v => m {(u,v)}) = Fintype.card V + c e.1.1 e.1.2 - 1) :
    (∀ r, 1 ≤ r → r ≤ d+1 →
      IsLeast {b : ℝ | ∃ y, SOS e r y ∧ objective c (projection y) = b}
        (Fintype.card V - 1 : ℝ)) ∧
    (∀ t, t ≤ d →
      IsLeast {b : ℝ | ∃ y, SA e t y ∧ objective c (projection y) = b}
        (Fintype.card V - 1 : ℝ)) := by
  have hopt (r : ℕ) (hr : 1 ≤ r) (hb : r ≤ d+1) :
      IsLeast {b : ℝ | ∃ y, SOS e r y ∧ objective c (projection y) = b}
        (Fintype.card V - 1 : ℝ) := by
    let y := StandardSOS.ofOrdered r m
    have hy := StandardSOS.of_subtourSOS hd hr hb hm
    have he : y {e} = 1 := by
      have h1 := (StandardSOS.projection_ofOrdered hr hm e.1.1 e.1.2).trans hf
      simpa only [y,projection,value,dif_pos e.2,LiteralLifting.eval,insert_empty_eq] using h1
    have hfix := FullOrder.fixed_full hr hy.psd (he.trans hy.normalized.symm)
    refine ⟨⟨_,sos_drop hr e hy hfix,?_⟩,?_⟩
    · rw [drop_value e c hs he,StandardSOS.objective_ofOrdered hr hm,hv]
      ring
    rintro _ ⟨Y,hY,rfl⟩
    obtain ⟨z,hz,hp⟩ := exists_sa hr hY
    rw [← hp]
    exact lower hz c hs hc
  refine ⟨hopt,?_⟩
  intro t ht
  obtain ⟨y,hy,hyv⟩ := (hopt (t+1) (by omega) (by omega)).1
  obtain ⟨z,hz,hp⟩ := exists_sa (by omega : 1 ≤ t+1) hy
  refine ⟨⟨z,hz,by rw [hp,hyv]⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact lower hw c hs hc

#print axioms exact_of_squares

end PathSystems
