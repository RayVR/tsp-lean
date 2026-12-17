import PathInstance
import GraphicTour
import ThetaPath
import ThetaPathUpper

/-!
The two paths have unit edge lengths in a connected graph.
The fractional optimum is the number of vertices minus one.
A shortest covering walk and a shortest Hamiltonian path have the same exact cost.
-/

namespace PathGap
open StandardSA TSPRealTours StretchRails

/-- The path gap approaches three halves for the two hierarchies on the same graph. -/
theorem graphic (d : ℕ) (hd : 1 ≤ d) :
    ∃ (n h : ℕ) (G : SimpleGraph (Fin n)) (e : Edge (Fin n)),
      let c := fun u v => (G.dist u v : ℝ)
      64 ≤ n ∧ d ≤ n ∧ n ≤ (540*(d+1))^(540*(d+1)) ∧
      Real.log n / Real.log (Real.log n) ≤ 1080 * d ∧
      G.Connected ∧
      (∀ r, 1 ≤ r → r ≤ d+1 →
        IsLeast {b : ℝ | ∃ y, PathSystems.SOS e r y ∧ objective c (projection y) = b}
          (n - 1 : ℝ)) ∧
      (∀ t, t ≤ d →
        IsLeast {b : ℝ | ∃ y, PathSystems.SA e t y ∧ objective c (projection y) = b}
          (n - 1 : ℝ)) ∧
      (3/2 - 1/(d:ℝ)) * (n-1) ≤ (n:ℝ) + h - 4 ∧
      (n:ℝ) + h - 4 < 3/2 * (n-1) ∧
      IsLeast {b : ℝ | ∃ l, (e.1.1 :: (l ++ [e.1.2])).Nodup ∧
        (∀ v, v ∈ e.1.1 :: (l ++ [e.1.2])) ∧ pathCost c e.1.1 l e.1.2 = b}
        ((n:ℝ) + h - 4) ∧
      IsLeast {b : ℝ | ∃ w : G.Walk e.1.1 e.1.2, (∀ v, v ∈ w.support) ∧ (w.length : ℝ) = b}
        ((n:ℝ) + h - 4) := by
  obtain ⟨n,h,G,e,L,P,h64,hdn,hn,hlog,hh,hlo,hhi,hG,hSOS,hSA,hc,hp,hcover,htwo,hu,
    hls,hps,hlt,hpt,hsize⟩ := PathInstance.instance_of_height d hd
  let c := GraphicTour.distance G
  have hcost : c = graphDist h L P := funext fun u => funext (hc u)
  have hcard : boundaryCount h P + 2*(h-1) = n := hsize.symm
  obtain ⟨l,hnd,hall,hq⟩ := ThetaPathUpper.exists_path_cost h hh L P hp hcover htwo hu
    e.1.1 e.1.2 ⟨hls,hps⟩ ⟨hlt,hpt⟩
  rw [Fintype.card_fin,← hcost] at hq
  have hopt : IsLeast {b : ℝ | ∃ a, (e.1.1 :: (a ++ [e.1.2])).Nodup ∧
      (∀ v, v ∈ e.1.1 :: (a ++ [e.1.2])) ∧ pathCost c e.1.1 a e.1.2 = b}
      ((n:ℝ) + h - 4) := by
    refine ⟨⟨l,hnd,hall,hq⟩,?_⟩
    rintro _ ⟨a,ha,ha',rfl⟩
    have hlow := ThetaPath.path_lower h L P hp hcover hh c hc hps hpt ha ha'
    rw [hcard, Nat.cast_sub (by omega : 4 ≤ n+h), Nat.cast_add, Nat.cast_ofNat] at hlow
    exact hlow
  exact ⟨n,h,G,e,h64,hdn,hn,hlog,hG,hSOS,hSA,hlo,hhi,hopt,
    GraphicTour.path_walk_optimum hG e.2.ne hopt⟩

#print axioms graphic

end PathGap
