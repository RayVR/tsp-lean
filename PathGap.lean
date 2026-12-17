import PathInstance
import GraphicTour
import ThetaPath
import ThetaPathUpper

/-!
The two paths have unit edge lengths in a connected graph.
The fractional optimum is the number of vertices minus one.
A shortest covering walk and a shortest Hamiltonian path have the same cost.
-/

namespace PathGap
open StandardSA TSPRealTours StretchRails

private theorem path_optima {n h : ℕ} (G : SimpleGraph (Fin n)) (e : Edge (Fin n))
    (L : Fin n → Fin 3) (P : Fin n → ℕ) (hh : 3 ≤ h) (hG : G.Connected)
    (hc : ∀ u v, (G.dist u v : ℝ) = graphDist h L P u v)
    (hp : ∀ v, P v ≤ h)
    (hcover : ∀ i : Fin 3, i ≠ 2 → ∀ j, j ≤ h → ∃ v, L v = i ∧ P v = j)
    (htwo : ∀ v, L v = 2 → P v = 0 ∨ P v = h)
    (hu : InteriorUnique h L P)
    (hls : L e.1.1 = 2) (hps : P e.1.1 = 0)
    (hlt : L e.1.2 = 2) (hpt : P e.1.2 = h)
    (hsize : n = boundaryCount h P + 2 * (h - 1)) :
    let c := GraphicTour.distance G
    IsLeast {b : ℝ | ∃ l, (e.1.1 :: (l ++ [e.1.2])).Nodup ∧
      (∀ v, v ∈ e.1.1 :: (l ++ [e.1.2])) ∧ pathCost c e.1.1 l e.1.2 = b}
      ((n : ℝ) + h - 4) ∧
    IsLeast {b : ℝ | ∃ w : G.Walk e.1.1 e.1.2,
      (∀ v, v ∈ w.support) ∧ (w.length : ℝ) = b} ((n : ℝ) + h - 4) := by
  let c := GraphicTour.distance G
  have hcost : c = graphDist h L P := funext fun u => funext (hc u)
  have hcard : boundaryCount h P + 2 * (h - 1) = n := hsize.symm
  obtain ⟨l, hnd, hall, hq⟩ := ThetaPathUpper.exists_path_cost h hh L P hp hcover htwo hu
    e.1.1 e.1.2 ⟨hls, hps⟩ ⟨hlt, hpt⟩
  rw [Fintype.card_fin, ← hcost] at hq
  have hopt : IsLeast {b : ℝ | ∃ a, (e.1.1 :: (a ++ [e.1.2])).Nodup ∧
      (∀ v, v ∈ e.1.1 :: (a ++ [e.1.2])) ∧ pathCost c e.1.1 a e.1.2 = b}
      ((n : ℝ) + h - 4) := by
    refine ⟨⟨l, hnd, hall, hq⟩, ?_⟩
    rintro _ ⟨a, ha, ha', rfl⟩
    have hlow := ThetaPath.path_lower h L P hp hcover hh c hc hps hpt ha ha'
    rw [hcard, Nat.cast_sub (by omega : 4 ≤ n + h), Nat.cast_add, Nat.cast_ofNat] at hlow
    exact hlow
  exact ⟨hopt, GraphicTour.path_walk_optimum hG e.2.ne hopt⟩

/-- A signed two-rail witness gives the graph path gap at each lower SA level. -/
theorem graphic_of_signed {W : Type} [Fintype W] [DecidableEq W]
    (n h d : ℕ) (lane : W → Fin 3) (pos : W → ℕ)
    (M : Finset (W × W) → ℝ) (s t : W)
    (hh : 3 ≤ h) (hcard : Fintype.card W = n)
    (hM : LiftedSubtour.Signed d M)
    (hp : ∀ v, pos v ≤ h)
    (hcover : ∀ i : Fin 3, i ≠ 2 → ∀ j, j ≤ h → ∃ v, lane v = i ∧ pos v = j)
    (hls : lane s = 2) (hps : pos s = 0)
    (hlt : lane t = 2) (hpt : pos t = h) (hfix : M {(s, t)} = 1)
    (htwo : ∀ v, lane v = 2 → pos v = 0 ∨ pos v = h)
    (hu : InteriorUnique h lane pos)
    (hcount : n = boundaryCount h pos + 2 * (h - 1))
    (hvalue : FractionalCuts.objective (graphDist h lane pos)
      (fun u v => M {(u, v)}) = (Fintype.card W : ℝ) + h - 1) :
    ∃ (G : SimpleGraph (Fin n)) (e : Edge (Fin n)),
      let c := fun u v => (G.dist u v : ℝ)
      G.Connected ∧
      (∀ r ≤ d, IsLeast
        {b : ℝ | ∃ y, PathSystems.SA e r y ∧ objective c (projection y) = b}
        (n - 1 : ℝ)) ∧
      (∀ k, 1 ≤ k → SubtourSquares.SubtourSOS k M →
        ∀ r, 1 ≤ r → r ≤ k + 1 →
          IsLeast {b : ℝ | ∃ y, PathSystems.SOS e r y ∧ objective c (projection y) = b}
            (n - 1 : ℝ)) ∧
      IsLeast {b : ℝ | ∃ l, (e.1.1 :: (l ++ [e.1.2])).Nodup ∧
        (∀ v, v ∈ e.1.1 :: (l ++ [e.1.2])) ∧ pathCost c e.1.1 l e.1.2 = b}
        ((n : ℝ) + h - 4) ∧
      IsLeast {b : ℝ | ∃ w : G.Walk e.1.1 e.1.2,
        (∀ v, v ∈ w.support) ∧ (w.length : ℝ) = b} ((n : ℝ) + h - 4) := by
  obtain ⟨G, e, L, P, hG, hSA, hSOS, hc, hp', hcover', htwo', hu',
    hls', hps', hlt', hpt', hsize⟩ :=
    PathInstance.instance_of_signed n h d lane pos M s t hh hcard hM hp hcover
      hls hps hlt hpt hfix htwo hu hcount hvalue
  have hpaths := path_optima G e L P hh hG hc hp' hcover' htwo' hu'
    hls' hps' hlt' hpt' hsize
  exact ⟨G, e, hG, hSA, hSOS, hpaths.1, hpaths.2⟩

/-- The path gap has limit three halves as the two hierarchy levels increase. -/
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
  have hpaths := path_optima G e L P hh hG hc hp hcover htwo hu
    hls hps hlt hpt hsize
  exact ⟨n, h, G, e, h64, hdn, hn, hlog, hG, hSOS, hSA, hlo, hhi,
    hpaths.1, hpaths.2⟩

#print axioms graphic
#print axioms graphic_of_signed

end PathGap
