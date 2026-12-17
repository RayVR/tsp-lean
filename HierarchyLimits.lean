import PathGap
import PathRounding
import ThetaGap

/-!
The lower bounds hold for graphs of unbounded size at each fixed level.
For paths, a three-halves bound for the linear program would be sharp
for each of the two hierarchies.
-/

namespace HierarchyLimits
open StandardSA TSPRealTours PathSystems

private theorem accuracy {α β : ℝ} (ha : α < β) (N : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ N ≤ d ∧ α < β - 1/(d:ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
  refine ⟨k+1+N,by omega,by omega,?_⟩
  have hle : (↑k+1 : ℝ) ≤ ↑(k+1+N : ℕ) := by push_cast; simp
  have h := (one_div_le_one_div_of_le (by positivity) hle).trans_lt hk
  linarith

/-- No factor below four thirds holds for all large graphs at the stated levels. -/
theorem cycle (t r N : ℕ) (hr : 1 ≤ r) {α : ℝ} (ha : α < 4/3) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      let c := GraphicTour.distance G
      N ≤ n ∧ 0 < n ∧ G.Connected ∧
      IsLeast {b : ℝ | ∃ y, Feasible t y ∧ objective c (projection y) = b} (n : ℝ) ∧
      IsLeast {b : ℝ | ∃ y, StandardSOS.Feasible r y ∧ objective c (projection y) = b}
        (n : ℝ) ∧
      (∀ a l, IsTour a l → α * n < pathCost c a l a) ∧
      (∀ a (w : G.Walk a a), (∀ v, v ∈ w.support) → α * n < w.length) := by
  obtain ⟨d,hd,hs,hα⟩ := accuracy ha (t+r+N)
  obtain ⟨n,h,G,h64,hdn,_,_,hg,hSOS,hSA,hlo,_,hopt,hw⟩ := ThetaGap.graphic d hd
  have hlt := (mul_lt_mul_of_pos_right hα
    (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega))).trans_le hlo
  exact ⟨n,G,by omega,by omega,hg,hSA t (by omega),hSOS r hr (by omega),
    fun a l hl => hlt.trans_le (hopt.2 ⟨a,l,hl,rfl⟩),
    fun a w h => hlt.trans_le (hw.2 ⟨a,w,h,rfl⟩)⟩

/-- No factor below three halves holds for all large graphs with specified endpoints. -/
theorem path (t r N : ℕ) (hr : 1 ≤ r) {α : ℝ} (ha : α < 3/2) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (e : Edge (Fin n)),
      let c := GraphicTour.distance G
      N ≤ n ∧ 2 ≤ n ∧ G.Connected ∧
      IsLeast {b : ℝ | ∃ y, SA e t y ∧ objective c (projection y) = b} (n-1 : ℝ) ∧
      IsLeast {b : ℝ | ∃ y, SOS e r y ∧ objective c (projection y) = b} (n-1 : ℝ) ∧
      ¬ pathAtMost e c (α * (n-1)) ∧
      (∀ w : G.Walk e.1.1 e.1.2, (∀ v, v ∈ w.support) → α * (n-1) < w.length) := by
  obtain ⟨d,hd,hs,hα⟩ := accuracy ha (t+r+N)
  obtain ⟨n,h,G,e,h64,hdn,_,_,hg,hSOS,hSA,hlo,_,hopt,hw⟩ := PathGap.graphic d hd
  have hn : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlt := (mul_lt_mul_of_pos_right hα (sub_pos.mpr hn)).trans_le hlo
  refine ⟨n,G,e,by omega,by omega,hg,hSA t (by omega),hSOS r hr (by omega),?_,
    fun w h => hlt.trans_le (hw.2 ⟨w,h,rfl⟩)⟩
  rintro ⟨l,hl,hall,hle⟩
  exact not_le_of_gt hlt ((hopt.2 ⟨l,hl,hall,rfl⟩).trans hle)

/-- A factor applies to all metric instances and all feasible points of the stated system. -/
def factors (H : ∀ {n}, Edge (Fin n) → (Finset (Edge (Fin n)) → ℝ) → Prop) : Set ℝ :=
  {α | ∀ (n : ℕ) (e : Edge (Fin n)) (c : Fin n → Fin n → ℝ),
    (∀ u, c u u = 0) → (∀ u v, 0 ≤ c u v) → (∀ u v, c u v = c v u) →
    (∀ u v w, c u w ≤ c u v + c v w) → ∀ y, H e y →
      pathAtMost e c (α * objective c (projection y))}

/-- The path Held–Karp upper bound implies the exact worst-case factor for each fixed level. -/
theorem sharp_of_heldKarp (t r : ℕ) (hr : 1 ≤ r)
    (hHK : ∀ (n : ℕ) (e : Edge (Fin n)) (c : Fin n → Fin n → ℝ),
      (∀ u, c u u = 0) → (∀ u v, 0 ≤ c u v) → (∀ u v, c u v = c v u) →
      (∀ u v w, c u w ≤ c u v + c v w) → ∀ x, HeldKarp e x →
        pathAtMost e c (3/2 * ∑ a : Edge (Fin n), c a.1.1 a.1.2 * x a)) :
    IsLeast (factors (fun e => SA e t)) (3/2) ∧
    IsLeast (factors (fun e => SOS e r)) (3/2) := by
  have lower (α : ℝ) (hα : α ∈ factors (fun e => SA e t) ∨
      α ∈ factors (fun e => SOS e r)) : 3/2 ≤ α := by
    by_contra! hlt
    obtain ⟨n,G,e,_,_,hg,hsa,hsos,hno,_⟩ := path t r 2 hr hlt
    let c := GraphicTour.distance G
    have h₀ (u) : c u u = 0 := by simp [c,GraphicTour.distance]
    have hn (u v) : 0 ≤ c u v := Nat.cast_nonneg _
    have hs (u v) : c u v = c v u := by simp [c,GraphicTour.distance,SimpleGraph.dist_comm (u := u)]
    have htri (u v w) : c u w ≤ c u v + c v w := by
      change (G.dist u w : ℝ) ≤ G.dist u v + G.dist v w
      exact_mod_cast hg.dist_triangle
    apply hno
    rcases hα with h | h
    · obtain ⟨y,hy,hv⟩ := hsa.1
      rw [← hv]
      exact h n e c h₀ hn hs htri y hy
    · obtain ⟨y,hy,hv⟩ := hsos.1
      rw [← hv]
      exact h n e c h₀ hn hs htri y hy
  refine ⟨⟨?_,fun _ h => lower _ (.inl h)⟩,⟨?_,fun _ h => lower _ (.inr h)⟩⟩
  · intro n e c h₀ hn hs htri y hy
    exact transfer (r := r) hs (hHK n e c h₀ hn hs htri) (Or.inl hy)
  · intro n e c h₀ hn hs htri y hy
    exact transfer (t := t) hs (hHK n e c h₀ hn hs htri) (Or.inr ⟨hr,hy⟩)

#print axioms cycle
#print axioms path
#print axioms sharp_of_heldKarp

end HierarchyLimits
