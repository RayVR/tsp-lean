import ChainStretch
import PathGap
import ThetaGap

/-!
A fixed improvement on four thirds for tours or three halves for paths requires a linear number of Sherali–Adams rounds.
For sums of squares, the lower bound on the same graphs grows with the square root of their size.
The number of vertices can be even or odd.
-/

namespace LinearGaps
open TSPRealTours StandardSA TerminalChains

/-- A connected graph on `n` vertices with a path gap. -/
theorem path (n d : ℕ) (hn : 44*d + 64 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (e : Edge (Fin n)) (b : ℝ),
      let c := GraphicTour.distance G
      G.Connected ∧
      (∀ t ≤ d, IsLeast {v : ℝ | ∃ y, PathSystems.SA e t y ∧ objective c (projection y) = v}
        (n-1 : ℝ)) ∧
      (∀ k : ℕ, 1 ≤ k → 4*(97*k+22)^2+5*(97*k+22) ≤ d → ∀ r, 1 ≤ r → r ≤ k+1 →
        IsLeast {v : ℝ | ∃ y, PathSystems.SOS e r y ∧ objective c (projection y) = v}
          (n-1 : ℝ)) ∧
      IsLeast {v : ℝ | ∃ l, (e.1.1 :: (l ++ [e.1.2])).Nodup ∧
        (∀ x, x ∈ e.1.1 :: (l ++ [e.1.2])) ∧ pathCost c e.1.1 l e.1.2 = v} b ∧
      IsLeast {v : ℝ | ∃ w : G.Walk e.1.1 e.1.2, (∀ x, x ∈ w.support) ∧ (w.length : ℝ) = v} b ∧
      3*((n:ℝ)-1) - (44*d+58) ≤ 2*b ∧ 2*b < 3*((n:ℝ)-1) := by
  let h := (n - (44*d+54))/2 + 1
  have hh : 3 ≤ h := by unfold h; omega
  obtain ⟨W,iW,eW,l,p,M,s,t,hcard,hM,hsq,hp,hcover,hu,hend,hcount,_,hval⟩ :=
    signed_stretch n h d false hh (by simp; unfold h; omega)
  obtain ⟨hls,hps,hlt,hpt,hfix,htwo⟩ := hend rfl
  simp only [Bool.false_eq_true,↓reduceIte,add_zero] at hcount hval
  rw [← add_sub_assoc] at hval
  obtain ⟨G,e,hg,hsa,hsos,hopt,hw⟩ := PathGap.graphic_of_signed n h d l p M s t hh hcard
    hM hp (fun i hi => hcover i (Or.inl hi)) hls hps hlt hpt hfix htwo hu hcount hval
  have hh₁ : (n:ℝ) ≤ 2*h + 44*d + 53 := by
    exact_mod_cast (show n ≤ 2*h + 44*d + 53 by unfold h; omega)
  have hh₂ : 2*(h:ℝ) ≤ n := by exact_mod_cast (show 2*h ≤ n by unfold h; omega)
  exact ⟨G,e,_,hg,hsa,(fun k hk hb => hsos k hk (hsq k hb)),hopt,hw,by linarith,by linarith⟩

/-- A connected graph on `n` vertices with a tour gap. -/
theorem cycle (n d : ℕ) (hn : 44*d + 64 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (b : ℝ),
      let c := GraphicTour.distance G
      G.Connected ∧
      (∀ t ≤ d, IsLeast {v : ℝ | ∃ y, Feasible t y ∧ objective c (projection y) = v} (n:ℝ)) ∧
      (∀ k : ℕ, 1 ≤ k → 4*(97*k+22)^2+5*(97*k+22) ≤ d → ∀ r, 1 ≤ r → r ≤ k+1 →
        IsLeast {v : ℝ | ∃ y, StandardSOS.Feasible r y ∧ objective c (projection y) = v}
          (n : ℝ)) ∧
      IsLeast {v : ℝ | ∃ a l, IsTour a l ∧ pathCost c a l a = v} b ∧
      IsLeast {v : ℝ | ∃ (a : Fin n) (w : G.Walk a a), (∀ x, x ∈ w.support) ∧ (w.length : ℝ) = v} b ∧
      4*(n:ℝ) - (44*d+62) ≤ 3*b ∧ 3*b < 4*(n:ℝ) := by
  let h := (n - (44*d+54))/3 + 1
  have hh : 3 ≤ h := by unfold h; omega
  obtain ⟨W,iW,eW,l,p,M,_,_,hcard,hM,hsq,hp,hcover,hu,_,hcount,_,hval⟩ :=
    signed_stretch n h d true hh (by simp; unfold h; omega)
  simp only [↓reduceIte,add_zero] at hcount hval
  obtain ⟨G,hg,hsa,hsos,hopt,hw⟩ := ThetaGap.graphic_of_signed n h d l p M hh hcard
    hM hp (fun i => hcover i (Or.inr rfl)) hu hcount hval
  have hh₁ : (n:ℝ) ≤ 3*h + 44*d + 53 := by
    exact_mod_cast (show n ≤ 3*h + 44*d + 53 by unfold h; omega)
  have hh₂ : 3*(h:ℝ) ≤ n := by exact_mod_cast (show 3*h ≤ n by unfold h; omega)
  exact ⟨G,_,hg,hsa,(fun k hk hb => hsos k hk (hsq k hb)),hopt,hw,by linarith,by linarith⟩

#print axioms cycle
#print axioms path

end LinearGaps
