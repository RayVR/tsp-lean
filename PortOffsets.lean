import GridDistance
import TurnPorts

/-!
# Distances at the ports of a bipartite graph

Each center stays at the middle of each distance coordinate.
A port moves by one unit towards its partner. The other coordinates
distinguish the centers and ports within a single graph.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum
noncomputable section

variable {V A : Type} {k K : ℕ}

private def mark (t : Option (PortName k)) (i : PortName k) (x y : ℕ) : ℕ :=
  match t with
  | none => if i.isRight then (if x < y then 2 else if y < x then 0 else 1) else 1
  | some j => if i.isRight = j.isRight then (if i = j then 2 else 0) else 1

private theorem mark_le (t : Option (PortName k)) (i : PortName k) (x y : ℕ) :
    mark t i x y ≤ 2 := by
  cases t <;> simp only [mark] <;> split_ifs <;> omega

/-- The scale applies to the base positions before the offsets. -/
def portPoint (K : ℕ) (u : V → A → ℕ) (tag : A → Option (PortName k))
    (m : PortSite V k → PortSite V k) (i : PortSite V k) (a : A) : ℕ :=
  K * u i.1 a + mark (tag a) i.2 (u i.1 a) (u (m i).1 a)

variable {u : V → A → ℕ} {tag : A → Option (PortName k)}
    {m : PortSite V k → PortSite V k} {i j : PortSite V k}

theorem port_range (hK : 4 ≤ K) {L : ℕ} (hr : ∀ v a, u v a < L)
    (i : PortSite V k) (a : A) : portPoint K u tag m i a < K * L := by
  have h := Nat.mul_le_mul_left K (show u i.1 a + 1 ≤ L from hr _ _)
  rw [mul_add,mul_one] at h
  unfold portPoint
  have := mark_le (tag a) i.2 (u i.1 a) (u (m i).1 a)
  omega

/-- Each of the two offsets costs at most one unit. -/
theorem port_distortion (a : A) (i j : PortSite V k) :
    Nat.dist (portPoint K u tag m i a) (portPoint K u tag m j a) ≤
        K * Nat.dist (u i.1 a) (u j.1 a) + 2 ∧
    K * Nat.dist (u i.1 a) (u j.1 a) ≤
        Nat.dist (portPoint K u tag m i a) (portPoint K u tag m j a) + 2 := by
  have := mark_le (tag a) i.2 (u i.1 a) (u (m i).1 a)
  have := mark_le (tag a) j.2 (u j.1 a) (u (m j).1 a)
  rw [← Nat.dist_mul_left]
  unfold portPoint Nat.dist
  omega

variable [Fintype A]

theorem port_bounds (i j : PortSite V k) :
    boxDist (portPoint K u tag m) i j ≤ K * boxDist u i.1 j.1 + 2 ∧
    K * boxDist u i.1 j.1 ≤ boxDist (portPoint K u tag m) i j + 2 := by
  constructor
  · apply Finset.sup_le
    intro a _
    exact (port_distortion (K := K) (u := u) (tag := tag) (m := m) a i j).1.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left K (box_coord u _ _ a)) _)
  by_cases ha : Nonempty A
  · obtain ⟨a,_,he⟩ := exists_mem_eq_sup univ univ_nonempty
      (fun a => Nat.dist (u i.1 a) (u j.1 a))
    unfold boxDist
    rw [he]
    exact (port_distortion (K := K) (u := u) (tag := tag) (m := m) a i j).2.trans
      (Nat.add_le_add_right (box_coord _ i j a) _)
  haveI := not_nonempty_iff.mp ha
  simp [boxDist]

private theorem mark_middle {i j : PortName k} (h : i.isRight ≠ j.isRight)
    (t : Option (PortName k)) (x y z : ℕ) : mark t i x y = 1 ∨ mark t j x z = 1 := by
  cases t with
  | none =>
    cases hi : i.isRight <;> cases hj : j.isRight <;> simp_all [mark]
  | some a =>
    by_cases he : i.isRight = a.isRight
    · have hn : j.isRight ≠ a.isRight := fun e => h (he.trans e.symm)
      exact .inr (by simp [mark,hn])
    exact .inl (by simp [mark,he])

/-- Distinct vertices at one site have distance one on opposite sides
and distance two on the same side. -/
theorem port_same (ht : ∀ t, ∃ a, tag a = some t)
    (hi : i.1 = j.1) (hn : i ≠ j) :
    boxDist (portPoint K u tag m) i j =
      if i.2.isRight = j.2.isRight then 2 else 1 := by
  have hne : j.2 ≠ i.2 := fun h => hn (Sigma.ext hi (heq_of_eq h.symm))
  apply le_antisymm
  · apply Finset.sup_le
    intro a _
    unfold portPoint
    rw [hi,Nat.dist_add_add_left]
    have := mark_le (tag a) i.2 (u j.1 a) (u (m i).1 a)
    have := mark_le (tag a) j.2 (u j.1 a) (u (m j).1 a)
    split
    · unfold Nat.dist; omega
    rename_i h
    have hh := mark_middle h (tag a) (u j.1 a) (u (m i).1 a) (u (m j).1 a)
    unfold Nat.dist
    omega
  obtain ⟨a,ha⟩ := ht i.2
  apply le_trans _ (box_coord _ i j a)
  unfold portPoint
  rw [hi,Nat.dist_add_add_left,ha]
  by_cases he : i.2.isRight = j.2.isRight
  · simp [mark,he,hne,Nat.dist]
  · simp [mark,he,Ne.symm he,Nat.dist]

theorem port_injective (hK : 4 ≤ K) (hu : Function.Injective u)
    (ht : ∀ t, ∃ a, tag a = some t) (m : PortSite V k → PortSite V k) :
    Function.Injective (portPoint K u tag m) := by
  intro i j h
  have he : boxDist (portPoint K u tag m) i j ≤ 0 :=
    Finset.sup_le fun a _ => by rw [h,Nat.dist_self]
  have hi : i.1 = j.1 := by
    by_contra hn
    obtain ⟨a,ha⟩ := Function.ne_iff.mp (mt (@hu i.1 j.1) hn)
    have hpos : 0 < boxDist u i.1 j.1 :=
      (Nat.dist_pos_of_ne ha).trans_le (box_coord u _ _ a)
    have := (Nat.le_mul_of_pos_right K hpos).trans
      (port_bounds (K := K) (m := m) (tag := tag) (u := u) i j).2
    omega
  by_contra hn
  rw [port_same ht hi hn] at he
  split at he <;> omega

private theorem mark_facing {x y x' y' : ℕ} (hK : 4 ≤ K)
    {s t : PortName k} (hi : s.isRight = true → x' = y)
    (hj : t.isRight = true → y' = x) (hne : x ≠ y) :
    Nat.dist (K*x + mark none s x x') (K*y + mark none t y y') +
      s.isRight.toNat + t.isRight.toNat = K * Nat.dist x y := by
  rw [← Nat.dist_mul_left]
  simp only [mark]
  rcases lt_or_gt_of_ne hne with h|h
  · have hxy := Nat.mul_le_mul_left K (show x + 1 ≤ y from h)
    rw [mul_add,mul_one] at hxy
    cases hs : s.isRight <;> cases ht : t.isRight <;>
      simp_all [Nat.dist,not_lt_of_ge h.le] <;> omega
  · have hyx := Nat.mul_le_mul_left K (show y + 1 ≤ x from h)
    rw [mul_add,mul_one] at hyx
    cases hs : s.isRight <;> cases ht : t.isRight <;>
      simp_all [Nat.dist,not_lt_of_ge h.le] <;> omega

/-- Across an external edge, either end can be its port or any center
in the same graph. Each port reduces the distance by one. -/
theorem port_across (hK : 4 ≤ K)
    (hgap : ∀ a, tag a ≠ none → Nat.dist (u i.1 a) (u j.1 a) < boxDist u i.1 j.1)
    (hpos : 0 < boxDist u i.1 j.1)
    (hi : i.2.isRight = true → (m i).1 = j.1)
    (hj : j.2.isRight = true → (m j).1 = i.1) :
    boxDist (portPoint K u tag m) i j + i.2.isRight.toNat + j.2.isRight.toNat =
      K * boxDist u i.1 j.1 := by
  have he (a : A) (ha : boxDist u i.1 j.1 = Nat.dist (u i.1 a) (u j.1 a)) :
      Nat.dist (portPoint K u tag m i a) (portPoint K u tag m j a) +
        i.2.isRight.toNat + j.2.isRight.toNat = K * boxDist u i.1 j.1 := by
    have ht : tag a = none := by
      by_contra hn
      exact (hgap a hn).ne ha.symm
    have hn : u i.1 a ≠ u j.1 a := by
      intro h
      rw [h,Nat.dist_self] at ha
      omega
    unfold portPoint
    rw [ht,ha]
    exact mark_facing hK (fun h => by rw [hi h]) (fun h => by rw [hj h]) hn
  haveI : Nonempty A := by
    by_contra h
    haveI : IsEmpty A := not_nonempty_iff.mp h
    simp [boxDist] at hpos
  have hi' : i.2.isRight.toNat ≤ 1 := by cases i.2.isRight <;> decide
  have hj' : j.2.isRight.toNat ≤ 1 := by cases j.2.isRight <;> decide
  apply le_antisymm
  · obtain ⟨a,_,ha⟩ := exists_mem_eq_sup univ univ_nonempty
      (fun a => Nat.dist (portPoint K u tag m i a) (portPoint K u tag m j a))
    change boxDist (portPoint K u tag m) i j = _ at ha
    rw [ha]
    rcases (box_coord u i.1 j.1 a).eq_or_lt with h|h
    · exact (he a h.symm).le
    have hlo := Nat.mul_le_mul_left K
      (show Nat.dist (u i.1 a) (u j.1 a) + 1 ≤ boxDist u i.1 j.1 from h)
    rw [mul_add,mul_one] at hlo
    have := (port_distortion (u := u) (tag := tag) (K := K) (m := m) a i j).1
    omega
  obtain ⟨a,_,ha⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun a => Nat.dist (u i.1 a) (u j.1 a))
  rw [← he a ha]
  exact Nat.add_le_add_right (Nat.add_le_add_right (box_coord _ i j a) _) _

#print axioms port_injective
#print axioms port_across

end
end RailBridge.Layers
