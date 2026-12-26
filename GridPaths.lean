import GridLift
import GridCover

/-!
# Recover a tour from an integral cover on an integer grid

The grid size can be chosen before the instance. The projected
metric charges a bounded amount to connect each open walk.
The total length of those walks covers the tours in all copies.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum
noncomputable section

/-- At selected square orders it suffices to cover an integer grid
subset by open walks. Charge each walk a fixed fee. The scale and
dimension are selected before the point set and the subtour point. -/
def GridTest (d : ℕ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ h : ℕ, 64 ≤ h ∧ q ∣ h ∧ ∃ s : ℕ, 2 ≤ s ∧
    ∀ (W : Type) [Fintype W] [DecidableEq W],
      Fintype.card W = (s*s)^(h^3) * (h*h) →
    ∀ (A : Type) [Fintype A], Fintype.card A = h^3 →
    ∀ u : W → A → ℕ, Function.Injective u → (∀ i a, u i a < 3*(h+1)*(s*s)) →
    ∀ y : W → W → ℝ, SubtourFeasible y → (∀ i j, y i j = 0 ∨ y i j = 1 / (d : ℝ)) →
    ∀ z : W → Bool, (∀ i j, z i = z j → y i j = 0) →
    (∀ i j, 0 < y i j → boxDist u i j ≤ 7*(h+1)) →
    ∃ P : List (List W), (∀ v, v ∈ P.flatten) ∧
      (P.map (listCost (fun i j => (boxDist u i j : ℝ)))).sum +
        (P.length : ℝ) * (2*((h : ℝ)+1)) ≤
      4/3 * objective (fun i j => (boxDist u i j : ℝ)) y + (Fintype.card W : ℝ)/2

variable {d : ℕ}

private theorem grid_margin {m h t c : ℝ} (hm : 0 < m) (hh : 64 ≤ h)
    (hc : c ≤ m * (t + 7*(h+1))) :
    4/3 * c + m * (h*h) / 2 < m * (4/3 * t + h*h) := by
  have hi : 4/3 * (7*(h+1)) < h*h/2 := by nlinarith
  linarith only [hc,mul_lt_mul_of_pos_left hi hm]

/-- A grid cover yields a full tour on the smaller input.
A walk can use any number of cities from any number of copies. -/
theorem GridTest.base_tour (H : GridTest d) (hd : 0 < d) (q : ℕ) (hq : 2 ≤ q) :
    ∃ h : ℕ, 64 ≤ h ∧ q ∣ h ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = h*h →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      (∀ i j, x i j = 0 ∨ x i j = 1 / (d : ℝ)) →
      ∀ z : V → Bool, (∀ i j, z i = z j → x i j = 0) →
      ∀ f : V → V → ℕ, (∀ i j, f i j = f j i) → (∀ i, f i i = 0) →
      (∀ i j, i ≠ j → 0 < f i j) → (∀ i j l, f i l ≤ f i j + f j l) →
      (∀ i j, f i j ≤ h+1) →
      ∃ l, IsTour r l ∧ pathCost (fun i j => (f i j : ℝ)) r l r ≤
        4/3 * objective (fun i j => (f i j : ℝ)) x + (h : ℝ) * h := by
  obtain ⟨h,hh,hdiv,s,hs,hgrid⟩ := H q hq
  refine ⟨h,hh,hdiv,?_⟩
  intro V _ _ hv r x hx hu z hz f fs fd fp ft fb
  classical
  let I := Fin (h^3) → Fin (s*s)
  have hcard : Fintype.card I = (s*s)^(h^3) := by simp [I,Fintype.card_fun]
  have hm : 0 < Fintype.card I := by rw [hcard]; positivity
  haveI : Nonempty I := Fintype.card_pos_iff.mp hm
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hv]; nlinarith)
  obtain ⟨σ,hσ,_,horb⟩ := grid_cycle (show 2 ≤ s*s by nlinarith) (h^3)
  obtain ⟨S,_,_,hS⟩ := half_neighbors hx r hd hu
  let y := point σ r S x
  have hy : SubtourFeasible y := point_feasible hx hS horb
  have hyu (i j) : y i j = 0 ∨ y i j = 1 / (d : ℝ) := by
    unfold y point
    split
    · exact hu _ _
    exact Or.inl rfl
  have hyz (i j) (he : z i.2 = z j.2) : y i j = 0 := by simp [y,point,hz _ _ he]
  have hk : Fintype.card V ≤ Fintype.card (Fin (h^3)) := by
    rw [hv,Fintype.card_fin,pow_succ,sq]
    exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hk
  let a := Function.invFun e
  have ha : Function.Surjective a := Function.invFun_surjective e.injective
  let u := site (n := s*s) (h+1) a f
  have hc : Fintype.card (I × V) = (s*s)^(h^3) * (h*h) := by
    rw [Fintype.card_prod,hcard,hv]
  obtain ⟨P,hP,hbound⟩ := hgrid (I × V) hc (Fin (h^3)) (Fintype.card_fin _) u
    (site_injective (by omega) ha fd fp fb) (site_range (by omega) fb)
    y hy hyu (fun i => z i.2) hyz (support_step fb hσ)
  let c (i j : V) := (f i j : ℝ)
  have ct (i j l) : c i l ≤ c i j + c j l := by unfold c; exact_mod_cast ft i j l
  have ht (i j l : I × V) : price r c i l ≤ price r c i j + price r c j l := by
    simp only [price,← sum_add_distrib]
    exact sum_le_sum fun _ _ => ct _ _ _
  let r₀ := (Classical.arbitrary I,r)
  have hb (p q : I × V) : price r c p q ≤ 2*((h : ℝ)+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (projected_le_box ha fd fs ft fb r p q).2
  have hp (p q : I × V) : 0 ≤ price r c p q :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  obtain ⟨l,hl,he⟩ := cover_tour (by positivity) hp ht hb
    (fun p q => (projected_le_box ha fd fs ft fb r p q).1) hP r₀
  have hcost : objective (fun i j => (boxDist u i j : ℝ)) y ≤
      (Fintype.card I : ℝ) * (objective c x + 7*((h : ℝ)+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using lift_cost ha hx hS fd fs ft fb hσ
  have hc' := grid_margin (by exact_mod_cast hm) (by exact_mod_cast hh) hcost
  rw [Fintype.card_prod,hv,Nat.cast_mul,Nat.cast_mul] at hbound
  by_contra! hgap
  exact (not_le_of_gt (lt_of_le_of_lt (he.trans hbound) hc'))
    (price_lower ct (fun l hl => (hgap l hl).le) hl)

theorem GridTest.paths (H : GridTest d) (hd : 0 < d) : PathTest (4/3) d := by
  intro q hq
  obtain ⟨h,hh,hdiv,ht⟩ := H.base_tour hd q hq
  refine ⟨h,Nat.le_of_dvd (by omega) hdiv,hdiv,?_⟩
  intro V _ _ hv x hx hu z hz f fs fd fp ft fb
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by rw [hv]; positivity)
  obtain ⟨l,hl,hle⟩ := ht V hv (Classical.arbitrary V) x hx hu z hz f fs fd fp ft fb
  have hb (i j) : (f i j : ℝ) ≤ (h : ℝ) + 1 := by exact_mod_cast fb i j
  obtain ⟨P,hP,hc⟩ := pieces_of_tour hv (fun i j => Nat.cast_nonneg _) (by positivity) hb hl
  exact ⟨P,hP,hc.trans hle⟩

#print axioms GridTest.base_tour
#print axioms GridTest.paths

end
end RailBridge.Layers
