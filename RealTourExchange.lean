import EuclideanCertificate
import TourExchange

namespace TSPRealTours

variable {V : Type*}

/-- Equality of the two sums of edges exchanged by a two-edge switch. -/
def SwitchBalanced (d : V → V → ℝ) : Prop :=
  ∀ i j k l : V, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    d i j + d k l = d i k + d j l

/-- On three or more vertices, balanced switches force a vertex potential.
Diagonal entries have no role in simple undirected tours. -/
theorem potential_of_switchBalanced (d : V → V → ℝ)
    (hsym : ∀ x y, d x y = d y x) (hquad : SwitchBalanced d)
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ p : V → ℝ, ∀ x y : V, x ≠ y → d x y = p x + p y := by
  classical
  let q : V → V → ℝ := fun x y => d x y - d x a - d y a
  have q_symm (x y : V) : q x y = q y x := by
    dsimp [q]
    linarith only [hsym x y]
  have row_eq {x y z : V} (hxa : x ≠ a) (hya : y ≠ a) (hza : z ≠ a)
      (hxy : x ≠ y) (hxz : x ≠ z) : q x y = q x z := by
    by_cases hyz : y = z
    · subst z
      rfl
    · dsimp [q]
      linarith only [hquad x y z a hxy hxz hxa hyz hya hza]
  have row_b (z : V) (hza : z ≠ a) (hzb : z ≠ b) : q b z = q b c :=
    row_eq (Ne.symm hab) hza (Ne.symm hac) (Ne.symm hzb) hbc
  have hconstant {x y : V} (hxa : x ≠ a) (hya : y ≠ a) (hxy : x ≠ y) :
      q x y = q b c := by
    by_cases hxb : x = b
    · subst x
      exact row_b y hya (Ne.symm hxy)
    · by_cases hyb : y = b
      · subst y
        exact (q_symm x b).trans (row_b x hxa hxb)
      · calc
          q x y = q x b := row_eq hxa hya (Ne.symm hab) hxy hxb
          _ = q b x := q_symm x b
          _ = q b c := row_b x hxa hxb
  let p : V → ℝ := fun x => if x = a then -(q b c) / 2 else d x a + q b c / 2
  refine ⟨p, ?_⟩
  intro x y hxy
  by_cases hxa : x = a
  · subst x
    simp only [p, if_pos rfl, if_neg (Ne.symm hxy)]
    linarith only [hsym a y]
  · by_cases hya : y = a
    · subst y
      simp only [p, if_neg hxa, if_pos rfl]
      ring
    · have h := hconstant hxa hya hxy
      dsimp [q] at h
      simp only [p, if_neg hxa, if_neg hya]
      linarith only [h]

/-- Follow a path from x, through xs in order, to z. -/
def pathCost (d : V → V → ℝ) (x : V) : List V → V → ℝ
  | [], z => d x z
  | y :: ys, z => d x y + pathCost d y ys z

theorem pathCost_snoc (d : V → V → ℝ) (x : V) (xs : List V) (y z : V) :
    pathCost d x (xs ++ [y]) z = pathCost d x xs y + d y z := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append, pathCost, ih, add_assoc]

theorem pathCost_reverse (d : V → V → ℝ) (hs : ∀ x y, d x y = d y x)
    (x : V) (xs : List V) (z : V) :
    pathCost d x xs z = pathCost d z xs.reverse x := by
  induction xs generalizing x with
  | nil => simpa only [List.reverse_nil, pathCost] using hs x z
  | cons a xs ih =>
    simp only [List.reverse_cons, pathCost_snoc, pathCost]
    rw [ih, hs x a]
    exact add_comm _ _

/-- The tour visits each vertex one time and returns to its anchor. -/
def IsTour (a : V) (xs : List V) : Prop :=
  xs.Nodup ∧ a ∉ xs ∧ ∀ v : V, v = a ∨ v ∈ xs

/-- A path reversal in two Hamiltonian tours gives the four-point switch. -/
theorem switchBalanced_of_constant_tours [Fintype V] (d : V → V → ℝ)
    (hs : ∀ x y, d x y = d y x)
    (hc : ∀ a xs ys, IsTour a xs → IsTour a ys →
      pathCost d a xs a = pathCost d a ys a) :
    SwitchBalanced d := by
  classical
  intro i j k l hij hik hil hjk hjl hkl
  let r := ((Finset.univ : Finset V).filter
    (fun x => x ≠ i ∧ x ≠ j ∧ x ≠ k ∧ x ≠ l)).toList
  have hr (x : V) : x ∈ r ↔ x ≠ i ∧ x ≠ j ∧ x ≠ k ∧ x ≠ l := by simp [r]
  have hnodup : r.Nodup := Finset.nodup_toList _
  have build (a b c : V) (xs : List V)
      (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hn : xs.Nodup)
      (hm : ∀ x : V, x ∈ xs ↔ x ≠ i ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c) :
      IsTour i (a :: (xs ++ [b,c])) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, not_or]
      refine ⟨⟨fun h => ((hm a).1 h).2.1 rfl, hab, hac⟩, ?_⟩
      apply List.Nodup.append hn
      · simp [hbc]
      · intro x hx hy
        have hx' := (hm x).1 hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        exact hy.elim hx'.2.2.1 hx'.2.2.2
    · simp [List.mem_append, hm, hia, hib, hic]
    · intro v
      by_cases hvi : v = i
      · exact Or.inl hvi
      by_cases hva : v = a
      · exact Or.inr (by simp [hva])
      by_cases hvb : v = b
      · exact Or.inr (by simp [hvb])
      by_cases hvc : v = c
      · exact Or.inr (by simp [hvc])
      exact Or.inr (by simp [List.mem_append, (hm v).2 ⟨hvi,hva,hvb,hvc⟩])
  have H₁ := build j k l r hij hik hil hjk hjl hkl hnodup hr
  have H₂ := build k j l r.reverse hik hij hil hjk.symm hkl hjl (List.nodup_reverse.mpr hnodup)
    (fun x => by simp only [List.mem_reverse, hr]; tauto)
  have h := hc i _ _ H₁ H₂
  change d i j + pathCost d j (r ++ [k,l]) i =
    d i k + pathCost d k (r.reverse ++ [j,l]) i at h
  rw [show r ++ [k,l] = (r ++ [k]) ++ [l] by simp,
      show r.reverse ++ [j,l] = (r.reverse ++ [j]) ++ [l] by simp] at h
  simp only [pathCost_snoc] at h
  rw [pathCost_reverse d hs j r k] at h
  linarith only [h]

#print axioms switchBalanced_of_constant_tours


open scoped BigOperators

theorem pathCost_sub (d e : V → V → ℝ) (x : V) (xs : List V) (z : V) :
    pathCost (fun u v => d u v - e u v) x xs z =
      pathCost d x xs z - pathCost e x xs z := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [pathCost, ih]
    ring

theorem pathCost_potential (p : V → ℝ) (x : V) (xs : List V) (z : V) :
    pathCost (fun u v => p u + p v) x xs z =
      p x + p z + 2 * (xs.map p).sum := by
  induction xs generalizing x with
  | nil => simp [pathCost]
  | cons y ys ih =>
    simp only [pathCost, ih, List.map_cons, List.sum_cons]
    ring

theorem pathCost_eq_offDiagonal (d e : V → V → ℝ)
    (h : ∀ u v, u ≠ v → d u v = e u v)
    (x : V) (xs : List V) (z : V) (hn : (x :: xs).Nodup)
    (hz : z ∉ x :: xs) :
    pathCost d x xs z = pathCost e x xs z := by
  induction xs generalizing x with
  | nil =>
    exact h x z (fun heq => hz (by simp [heq]))
  | cons y ys ih =>
    have hxy : x ≠ y := fun heq => (List.nodup_cons.mp hn).1 (by simp [heq])
    have htail := ih y (List.nodup_cons.mp hn).2 (fun hm => hz (List.mem_cons_of_mem _ hm))
    simp only [pathCost, h x y hxy, htail]

theorem tourCost_of_potential [Fintype V] (d : V → V → ℝ)
    (p : V → ℝ) (hp : ∀ u v, u ≠ v → d u v = p u + p v)
    (a b : V) (hab : a ≠ b) (xs : List V) (hx : IsTour a xs) :
    pathCost d a xs a = 2 * ∑ v, p v := by
  classical
  have hf : (a :: xs).toFinset = Finset.univ := by
    ext v
    simpa only [List.mem_toFinset, List.mem_cons, Finset.mem_univ, iff_true]
      using hx.2.2 v
  have hsum : (∑ v : V, p v) = ((a :: xs).map p).sum := by
    rw [← hf, List.sum_toFinset p (List.nodup_cons.mpr ⟨hx.2.1,hx.1⟩)]
  cases xs with
  | nil =>
    exact (hab.symm ((hx.2.2 b).resolve_right (by simp))).elim
  | cons y ys =>
    have hay : a ≠ y := fun heq => hx.2.1 (by simp [heq])
    have hrest := pathCost_eq_offDiagonal d (fun u v => p u + p v) hp
      y ys a hx.1 hx.2.1
    rw [hsum]
    simp only [pathCost, hp a y hay, hrest, pathCost_potential, List.map_cons, List.sum_cons]
    ring

/-- Equality of all tour cost differences characterizes endpoint reweighting on a complete graph.
    The graph has real costs and three or more vertices.
    The costs on the diagonal are arbitrary. -/
theorem tourGaps_iff_vertexPotential [Fintype V]
    (d e : V → V → ℝ) (hd : ∀ x y, d x y = d y x)
    (he : ∀ x y, e x y = e y x) (a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∀ i j xs ys, IsTour i xs → IsTour j ys →
      pathCost d i xs i - pathCost d j ys j = pathCost e i xs i - pathCost e j ys j)
    ↔ (∃ p : V → ℝ, ∀ u v, u ≠ v → d u v - e u v = p u + p v) := by
  constructor
  · intro h
    refine potential_of_switchBalanced (fun u v => d u v - e u v)
      (fun u v => by simp only [hd u v, he u v]) (?_) a b c hab hac hbc
    apply switchBalanced_of_constant_tours
    · intro u v
      simp only [hd u v, he u v]
    · intro i xs ys hx hy
      rw [pathCost_sub, pathCost_sub]
      linarith only [h i i xs ys hx hy]
  · rintro ⟨p, hp⟩ i j xs ys hx hy
    have hcost (u : V) (us : List V) (ht : IsTour u us) :
        pathCost (fun x y => d x y - e x y) u us u = 2 * ∑ v, p v := by
      by_cases hua : u = a
      · exact tourCost_of_potential _ p hp u b (hua ▸ hab) us ht
      · exact tourCost_of_potential _ p hp u a hua us ht
    have h₁ := hcost i xs hx
    have h₂ := hcost j ys hy
    rw [pathCost_sub] at h₁ h₂
    linarith only [h₁, h₂]

#print axioms tourGaps_iff_vertexPotential

/-- A cost inequality for each edge gives the same inequality for each path. -/
theorem pathCost_mono {α : Type*} (f g : α → α → ℝ) (h : ∀ u v, f u v ≤ g u v)
    (a : α) (l : List α) (z : α) :
    pathCost f a l z ≤ pathCost g a l z := by
  induction l generalizing a with
  | nil => exact h a z
  | cons b l ih => exact add_le_add (h a b) (ih b)

/-- The sum of the edge costs gives the sum of the path costs. -/
theorem pathCost_add {α : Type*} (f g : α → α → ℝ) (a : α) (l : List α) (z : α) :
    pathCost (fun u v => f u v + g u v) a l z = pathCost f a l z + pathCost g a l z := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [pathCost, ih]
    ring

/-- A constant factor scales the path cost. -/
theorem pathCost_const_mul {α : Type*} (k : ℝ) (f : α → α → ℝ) (a : α) (l : List α)
    (z : α) :
    pathCost (fun u v => k * f u v) a l z = k * pathCost f a l z := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [pathCost, ih]
    ring

end TSPRealTours
