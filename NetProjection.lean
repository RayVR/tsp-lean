import NetCover

/-!
# Projection of a cover of neighborhoods

A single visit to a neighborhood suffices for its entire graph.
Project the walks to the original vertices. The bound on their
number pays for one step per walk at the smaller prices.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum
noncomputable section

open CutObjectives

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A]
    {d k K r s n L : ℕ} {g : ℕ → ℕ} {u : V → A → ℕ}
    {x : V → V → ℝ} {c : V → V → ℝ}

omit [Fintype V] [DecidableEq V] in
private theorem port_price {tag : A → Option (PortName k)} {m : PortSite V k → PortSite V k}
    (h : ∀ i j, c i j ≤ ((K : ℝ) - 2) * boxDist u i j)
    (i j : PortSite V k) :
    c i.1 j.1 ≤ (boxDist (portPoint K u tag m) i j : ℝ) := by
  apply (h _ _).trans
  have he : K * boxDist u i.1 j.1 ≤ boxDist (portPoint K u tag m) i j +
      2 * boxDist u i.1 j.1 := by
    by_cases hz : boxDist u i.1 j.1 = 0
    · simp [hz]
    have := (port_bounds (K := K) (m := m) (tag := tag) (u := u) i j).2
    omega
  rw [sub_mul,sub_le_iff_le_add]
  exact_mod_cast he

private theorem port_value {tag : A → Option (PortName k)} {m : PortSite V k → PortSite V k}
    {y : PortSite V k → PortSite V k → ℝ} (hy : SubtourFeasible y)
    (he : ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      objective (fun i j => c i.1 j.1) y = objective c x) :
    objective (fun i j => (boxDist (portPoint K u tag m) i j : ℝ)) y ≤
      K * objective (fun i j => (boxDist u i j : ℝ)) x +
        2 * (Fintype.card (PortSite V k) : ℝ) := by
  let w (i j) := (boxDist u i j : ℝ)
  have h := HalfCuts.objective_mono (d := fun i j => (K : ℝ) * w i.1 j.1 + (↑(2 : ℕ) : ℝ))
    (c := fun i j => (boxDist (portPoint K u tag m) i j : ℝ)) hy
    (fun i j => by dsimp only [w]; exact_mod_cast (port_bounds (K := K) (m := m)
      (tag := tag) (u := u) i j).1)
  have hw (i) : w i i = 0 := by
    have hz : boxDist u i i ≤ 0 := Finset.sup_le fun a _ => by rw [Nat.dist_self]
    simp [w,Nat.eq_zero_of_le_zero hz]
  rw [objective_add,objective_mul,he w (fun i j => by simp only [w,box_symm u i j]) hw,
    HalfCuts.objective_const hy 2,Nat.cast_ofNat] at h
  exact h

/-- The error is linear in the number of expanded vertices.
It has no factor for the number of steps of the walks. -/
theorem NetAt.project (H : NetAt d g r s n) (hd : 0 < d) (hr : 3 ≤ r) (hK : r+2 ≤ K)
    (hw : 3 ≤ Fintype.card (PortSite V (2*d)))
    (hn : n ≤ Fintype.card (PortSite V (2*d)))
    (hm : s ∣ Fintype.card (PortSite V (2*d)))
    (ha : Fintype.card A = (r*s)^2)
    (hsize : Fintype.card A ≤ Fintype.card (PortSite V (2*d)))
    (hg : Fintype.card A ≤ g (Fintype.card (PortSite V (2*d))))
    (hvol : (K*L)^Fintype.card A ≤
      g (Fintype.card (PortSite V (2*d))) * Fintype.card (PortSite V (2*d)))
    (hu : Function.Injective u) (hL : ∀ i a, u i a < L)
    (hx : SubtourFeasible x) (hx' : ∀ i j, x i j = 0 ∨ x i j = 1 / (d : ℝ))
    {z : V → Bool} (hz : ∀ i j, z i = z j → x i j = 0)
    {tag : A → Option (PortName (2*d))} (ht : ∀ t, ∃ a, tag a = some t)
    (hgap : ∀ v w, 0 < x v w → ∀ a, tag a ≠ none →
      Nat.dist (u v a) (u w a) < boxDist u v w)
    (hstep : ∀ v w, 0 < x v w → K * boxDist u v w + 2 ≤ r*s)
    (hc : ∀ i j, c i j ≤ ((K : ℝ) - 2) * boxDist u i j)
    (hpos : ∀ i j, 0 ≤ c i j) (htri : ∀ i j l, c i l ≤ c i j + c j l)
    (hdiam : ∀ i j, c i j ≤ (r : ℝ) * s) (o : V) :
    ∃ l, IsTour o l ∧ pathCost c o l o ≤
      4/3 * (K * objective (fun i j => (boxDist u i j : ℝ)) x +
        2 * (Fintype.card (PortSite V (2*d)) : ℝ)) +
        2 * Fintype.card (PortSite V (2*d)) * (r : ℝ) := by
  obtain ⟨y,a,m,hy,hy',ha',he,hcost⟩ := turn_ports hx hd hx' hz
  let w := portPoint K u tag m
  have hk : 4 ≤ K := by omega
  obtain ⟨hturn,hshort⟩ := port_turns hx hy he hk hu ht hgap
  have hsep (i j) : boxDist w i j ≤ 2 ∨ r ≤ boxDist w i j := by
    by_cases h : boxDist w i j < r
    · have h₁ := port_close hu hK h
      have h₂ := (port_bounds (K := K) (u := u) (tag := tag) (m := m) i j).1
      have h₃ : boxDist u i.1 j.1 = 0 := Nat.eq_zero_of_le_zero
        (Finset.sup_le fun b _ => by rw [h₁,Nat.dist_self])
      exact .inl (by simpa [h₃] using h₂)
    exact .inr (le_of_not_gt h)
  have hedge (i j) (h : 0 < y i j) :
      boxDist w i j = 1 ∨ r ≤ boxDist w i j ∧ boxDist w i j ≤ r*s := by
    by_cases h₁ : i.1 = j.1
    · exact .inl (hshort i j h h₁)
    have h₂ := (he i j h).resolve_left (fun hh => h₁ hh.1)
    refine .inr ⟨le_of_not_gt (fun h => h₁ (port_close hu hK h)),?_⟩
    exact (port_bounds i j).1.trans (hstep _ _ h₂.1)
  obtain ⟨P,hP,hprice⟩ := H _ A w y
    ⟨hw,hn,hm,ha,hsize,hg,⟨_,hvol,port_range hk hL⟩,port_injective hk hu ht m,
      hy,hy',⟨a,ha'⟩,hsep,hedge,hturn⟩
  have hcover (v) : ∃ i ∈ P.flatten, i.1 = v := by
    obtain ⟨i,hi,hv⟩ := hP ⟨v,.inr ⟨0,by omega⟩⟩
    exact ⟨i,hi,(port_close hu hK hv).symm⟩
  obtain ⟨l,hl,hll⟩ := projected_cover Sigma.fst (by positivity) hpos htri hdiam
    (port_price (m := m) (tag := tag) hc) hcover o
  have hw' := port_value (K := K) (u := u) (tag := tag) (m := m) hy hcost
  refine ⟨l,hl,hll.trans ?_⟩
  unfold w at hprice
  linarith only [hprice,hw']

#print axioms NetAt.project

end
end RailBridge.Layers
