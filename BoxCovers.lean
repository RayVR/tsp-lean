import GridPaths

/-!
# Open walks in an integer box

The dimension and the number of grid sites per city can grow
arbitrarily slowly. Only positive edges of the subtour point must
be short. Each walk can have a different length.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum
noncomputable section

/-- A covering test in an integer box. The same function limits
the number of coordinates and the ratio of box sites to cities. -/
def BoxCover (d : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W], 3 ≤ Fintype.card W →
  ∀ (A : Type) [Fintype A], Fintype.card A ≤ Fintype.card W →
    Fintype.card A ≤ g (Fintype.card W) →
  ∀ L : ℕ, L ^ Fintype.card A ≤ g (Fintype.card W) * Fintype.card W →
  ∀ u : W → A → ℕ, Function.Injective u → (∀ i a, u i a < L) →
  ∀ y : W → W → ℝ, SubtourFeasible y → (∀ i j, y i j = 0 ∨ y i j = 1 / (d : ℝ)) →
  ∀ z : W → Bool, (∀ i j, z i = z j → y i j = 0) →
  (∀ i j, 0 < y i j → (boxDist u i j)^2 ≤ Fintype.card A) →
  ∃ P : List (List W), (∀ v, v ∈ P.flatten) ∧
    P.length * Fintype.card A ≤ Fintype.card W ∧
    (P.map (listCost (fun i j => (boxDist u i j : ℝ)))).sum ≤
      4/3 * objective (fun i j => (boxDist u i j : ℝ)) y + (Fintype.card W : ℝ)/4

variable {d : ℕ} {g : ℕ → ℕ}

/-- Apply the uniform bound to the maximum distance in a finite box. -/
theorem PathTest.box_tour (H : PathTest (4/3) d) (hd : 0 < d)
    {W A : Type} [Fintype W] [DecidableEq W] [Fintype A] (hn : 3 ≤ Fintype.card W)
    (u : W → A → ℕ) {y : W → W → ℝ} (hy : SubtourFeasible y)
    (hu : ∀ i j, y i j = 0 ∨ y i j = 1 / (d : ℝ))
    (hz : ∃ z : W → Bool, ∀ i j, z i = z j → y i j = 0) :
    ∃ (r : W) (l : List W), IsTour r l ∧
      pathCost (fun i j => (boxDist u i j : ℝ)) r l r ≤
        4/3 * objective (fun i j => (boxDist u i j : ℝ)) y := by
  have ht := (uniform_iff_paths (by norm_num : (0 : ℝ) ≤ 4/3) hd).mpr H
  obtain ⟨z,hz⟩ := hz
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  let c (i j : W) := (boxDist u i j : ℝ)
  have hs (i j) : c i j = c j i := by simp only [c,box_symm u i j]
  have hd' (i) : c i i = 0 := by
    have hz : boxDist u i i = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le fun a _ =>
      (Nat.dist_self (u i a)).le)
    simp [c,hz]
  have hn' (i j) : 0 ≤ c i j := Nat.cast_nonneg _
  have hc (i j l) : c i l ≤ c i j + c j l := by unfold c; exact_mod_cast box_triangle u i j l
  let r := Classical.arbitrary W
  exact ⟨r,ht W hn r y hy hu z hz c hs hd' hn' hc⟩

/-- Open a tour at one edge. The resulting list has no repetitions. -/
theorem PathTest.box_cover (H : PathTest (4/3) d) (hd : 0 < d) (g : ℕ → ℕ) :
    BoxCover d g := by
  intro W _ _ hn A _ hdim _ L _ u _ _ y hy hu z hz _
  obtain ⟨r,l,hl,hcost⟩ := H.box_tour hd hn u hy hu ⟨z,hz⟩
  let c (i j : W) := (boxDist u i j : ℝ)
  refine ⟨[r :: l],?_,by simpa using hdim,?_⟩
  · intro v
    simpa using List.mem_cons.mpr (hl.2.2 v)
  obtain ⟨a,ha⟩ := close_cost c r l
  rw [ha] at hcost
  have hl' := (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) (boxDist u a r))).trans hcost
  simpa [c] using hl'.trans (le_add_of_nonneg_right
    (by positivity : (0 : ℝ) ≤ (Fintype.card W : ℝ)/4))

private theorem cube_bounds {h : ℕ} (hh : 64 ≤ h) :
    (7*(h+1))^2 ≤ h^3 ∧ 2*(h+1)*4 ≤ h^3 := by
  have h₁ : 7*(h+1) ≤ 8*h := by omega
  have h₂ := Nat.pow_le_pow_left h₁ 2
  have h₃ := Nat.mul_le_mul_right (h^2) hh
  constructor <;> nlinarith

/-- For fixed scales and dimension the order can exceed any threshold.
The number of box sites per city is bounded independently of the order. -/
theorem site_count {g : ℕ → ℕ} (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m)
    (n L D : ℕ) (hD : 0 < D) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ a ≥ b, ∀ N : ℕ, a^D ≤ N →
      3 ≤ N ∧ n ≤ N ∧ D ≤ N ∧ D ≤ g N ∧ (L*a)^D ≤ g N * N := by
  obtain ⟨n',hn'⟩ := hg (max D (L^D))
  let b := n+n'+D+3
  refine ⟨b,by unfold b; omega,?_⟩
  intro a ha N hN
  have hb : n+n'+D+3 ≤ N :=
    ha.trans ((Nat.le_self_pow (by omega : D ≠ 0) a).trans hN)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hn' N (by omega))
  exact ⟨by omega,by omega,by omega,h₁,by rw [mul_pow]; exact Nat.mul_le_mul h₂ hN⟩

/-- For fixed tile size, the number of coordinates and the box volume
per city are bounded independently of the number of copies. -/
theorem BoxCover.grid (H : BoxCover d g)
    (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) : GridTest d := by
  intro q hq
  let h := 64*q
  have hh : 64 ≤ h := by unfold h; omega
  let k := h^3
  have hk : 1 ≤ k := by change 0 < h^3; positivity
  obtain ⟨s,hs,hvol⟩ := site_count hg 0 (3*(h+1)) k hk
  refine ⟨h,hh,dvd_mul_left _ _,s,hs,?_⟩
  intro W _ _ hw A _ ha u hi hr y hy hu z hz he
  have h₂ : (s*s)^k ≤ Fintype.card W := by
    rw [hw]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨hW,_,h₃,h₄,h₅⟩ := hvol (s*s) (Nat.le_mul_of_pos_right _ (by omega)) _ h₂
  have hv : (3*(h+1)*(s*s))^Fintype.card A ≤ g (Fintype.card W) * Fintype.card W :=
    ha.symm ▸ h₅
  have hsize : Fintype.card A = k := ha
  have hstep (i j) (hp : 0 < y i j) : (boxDist u i j)^2 ≤ Fintype.card A := by
    rw [ha]
    exact (Nat.pow_le_pow_left (he i j hp) _).trans (cube_bounds hh).1
  obtain ⟨P,hP,hlen,hcost⟩ := H W (by omega) A (by omega) (by omega) _ hv u hi hr
    y hy hu z hz hstep
  refine ⟨P,hP,?_⟩
  have hf : (P.length : ℝ) * (2*((h : ℝ)+1)) ≤ (Fintype.card W : ℝ)/4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4),mul_assoc]
    rw [ha] at hlen
    exact_mod_cast (Nat.mul_le_mul_left P.length (cube_bounds hh).2).trans hlen
  linarith only [hcost,hf]

theorem paths_iff_box (hd : 0 < d) (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    PathTest (4/3) d ↔ BoxCover d g :=
  ⟨fun h => h.box_cover hd _,fun h => (h.grid hg).paths hd⟩

#print axioms site_count
#print axioms BoxCover.grid
#print axioms paths_iff_box

end
end RailBridge.Layers
