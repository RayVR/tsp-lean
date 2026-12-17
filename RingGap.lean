import RingWitness
import RingUpper
import RailRates
import ThetaPath
import GraphicTour

/-!
A shortest path through all vertices between opposite endpoints costs three halves of the cycle length minus two.
The two standard hierarchies give much smaller costs on the metric closure of this cycle.
-/

namespace RingGap
open TSPRealTours StandardSA RingUpper

/-- The explicit path and the shortest walk that visits all vertices have the same cost. -/
theorem optimum (h : ℕ) (hh : 3 ≤ h) :
    let s := start h hh
    let t := finish h hh
    let c := GraphicTour.distance (graph h)
    (s :: (path h hh ++ [t])).Nodup ∧ (∀ v, v ∈ s :: (path h hh ++ [t])) ∧
    pathCost c s (path h hh) t = 3*(h:ℝ)-2 ∧
    (∀ l, (s :: (l ++ [t])).Nodup → (∀ v, v ∈ s :: (l ++ [t])) →
      3*(h:ℝ)-2 ≤ pathCost c s l t) ∧
    IsLeast {b : ℝ | ∃ w : (graph h).Walk s t,
      (∀ v, v ∈ w.support) ∧ (w.length : ℝ) = b} (3*(h:ℝ)-2) := by
  intro s t c
  have hu : pathCost c s (path h hh) t = 3*(h:ℝ)-2 := by
    rw [path_cost h hh c (by
      intro u v
      rw [Nat.cast_min]
      exact distance h hh u v)]
    rw [Nat.cast_sub (show 2 ≤ 3*h by omega)]
    push_cast
    rfl
  have hp (u) : pos h u ≤ h := by
    unfold pos
    split <;> omega
  have hcover (i : Fin 3) (hi : i ≠ 2) (j : ℕ) (hj : 0 < j) (hjt : j < h) :
      ∃ v, lane h v = i ∧ pos h v = j := by
    fin_cases i
    · exact ⟨⟨j,by omega⟩,by simp [lane,hjt.le],by simp [pos,hjt.le]⟩
    · have hle : ¬ 2*h-j ≤ h := by omega
      refine ⟨⟨2*h-j,by omega⟩,by simp [lane,hle],?_⟩
      simp only [pos,hle,↓reduceIte]
      omega
    · exact (hi rfl).elim
  have hl (l) (hn : (s :: (l ++ [t])).Nodup) (hm : ∀ v, v ∈ s :: (l ++ [t])) :
      3*(h:ℝ)-2 ≤ pathCost c s l t := by
    rw [show c = ThetaMetric.dist h (lane h) (pos h) from
      funext fun u => funext (distance_theta h hh u)]
    exact ThetaPath.pure_lower h _ _ hp hcover hh
      (by simp [s,start,pos]) (by simp [t,finish,pos]) hn hm
  refine ⟨full_nodup h hh,full_mem h hh,hu,hl,?_⟩
  have hne : s ≠ t := (endpoints h hh).2.ne
  refine GraphicTour.path_walk_optimum (connected h hh) hne
    ⟨⟨_,full_nodup h hh,full_mem h hh,hu⟩,?_⟩
  rintro b ⟨l,hn,hm,rfl⟩
  exact hl l hn hm

/-- The path hierarchy gap tends to three halves even on cycle metrics. -/
theorem gap (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ H : ℕ, N ≤ H → ∃ hh : 3 ≤ H,
      let s := start H hh
      let t := finish H hh
      let e := endpoints H hh
      let G := graph H
      let n := 2*H
      let c := GraphicTour.distance G
      G.Connected ∧ (∀ u, G.degree u = 2) ∧
      IsLeast {b : ℝ | ∃ w : G.Walk s t,
        (∀ v, v ∈ w.support) ∧ (w.length : ℝ) = b} (3*(H:ℝ)-2) ∧
      (s :: (path H hh ++ [t])).Nodup ∧ (∀ v, v ∈ s :: (path H hh ++ [t])) ∧
      pathCost c s (path H hh) t = 3*(H:ℝ)-2 ∧
      (∀ l, (s :: (l ++ [t])).Nodup → (∀ v, v ∈ s :: (l ++ [t])) →
        3*(H:ℝ)-2 ≤ pathCost c s l t) ∧
      ∃ x : Fin n → Fin n → ℝ, (n:ℝ)-1 ≤ objective c x ∧
        (3/2 - ε) * objective c x < 3*(H:ℝ)-2 ∧
        (∀ j : ℕ, (j:ℝ)^2 ≤ δ*n → ∃ y, PathSystems.SA e j y ∧ projection y = x) ∧
        (∀ r : ℕ, 1 ≤ r → (r:ℝ)^4 ≤ δ*n → ∃ y, PathSystems.SOS e r y ∧ projection y = x) := by
  obtain ⟨δ,hδ,N,hN⟩ := RailRates.levels ε hε
  refine ⟨δ,hδ,N,?_⟩
  intro H hn
  obtain ⟨d,k,hH,hk,hkd,hd₂,hk₄,_,herr⟩ := hN H hn
  have hh : 3 ≤ H := by omega
  refine ⟨hh,?_⟩
  intro s t e G n c
  have hc := connected H hh
  obtain ⟨ht,hmem,hcost,hl,hw⟩ := optimum H hh
  refine ⟨hc,degree_two H hh,hw,ht,hmem,hcost,hl,?_⟩
  obtain ⟨x,hx,ha,hq⟩ := witness H d hh (by omega) hH
  have hn' : (n:ℝ) = 2*(H:ℝ) := by unfold n; push_cast; rfl
  have hx₀ : (n:ℝ)-1 ≤ objective c x := by
    obtain ⟨y,hy,rfl⟩ := ha 0 (by omega)
    simpa only [Fintype.card_fin] using PathSystems.lower hy c
      (fun u v => congrArg Nat.cast SimpleGraph.dist_comm)
      (fun u v h => by
        change (1 : ℝ) ≤ ((graph H).dist _ _ : ℝ)
        exact_mod_cast hc.pos_dist_of_ne h)
  have hδn : δ*n ≤ δ*(3*((H:ℝ)+1)) := by
    rw [hn']
    exact mul_le_mul_of_nonneg_left (by linarith [(show 0 ≤ (H:ℝ) by positivity)]) hδ.le
  refine ⟨x,hx₀,?_,?_,?_⟩
  · change objective c x ≤ _ at hx
    have hh' : 3 ≤ (H:ℝ) := by exact_mod_cast hh
    have h₁ : (H:ℝ) ≤ objective c x := by linarith
    have herr₀ : 0 ≤ 2*(44*(d:ℝ)+54)*(22*d+27) := by positivity
    linarith only [hx,herr,herr₀,mul_le_mul_of_nonneg_left h₁ hε.le]
  · intro j hj
    have h : j^2 ≤ d^2 := by exact_mod_cast (hj.trans hδn).trans hd₂
    exact ha j ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h)
  · intro r hr hr'
    have h : r^4 ≤ k^4 := by exact_mod_cast (hr'.trans hδn).trans hk₄
    have hle := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp h
    exact hq k hk hkd r hr (by omega)

#print axioms optimum
#print axioms gap

end RingGap
