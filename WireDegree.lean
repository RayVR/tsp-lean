import DirectedNetwork

/-!
Each vertex in `network r k` is the start of `2` arcs.
In `wiring r k`, each outer end is the start of `1` arc and each interior vertex is the start of `2` arcs.
-/

namespace DirectedGap

/-- The type `Inside r k` has decidable equality. -/
local instance insideDecidableEq (r : ℕ) : (k : ℕ) → DecidableEq (Inside r k)
  | 0 => inferInstanceAs (DecidableEq (Fin r))
  | k+1 =>
    letI := insideDecidableEq r k
    inferInstanceAs (DecidableEq (Children r (Inside r k)))

variable {V E : Type} {r : ℕ}

/-- This theorem gives the sum of arcs in `rows pin` with start `v`. -/
theorem rows_degree [DecidableEq V] (pin : Fin r → Bool → V) (v : Ends V) :
    (∑ e : Step r, if (rows pin e).1 = v then 1 else 0 : ℕ) =
      Sum.elim (fun _ => 1)
        (fun x =>
          (∑ i : Fin r, if pin i true = x then 1 else 0) +
          (∑ i : Fin r, if pin i false = x then 1 else 0)) v := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [rows, orient, ↓reduceIte, Bool.false_eq_true]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  cases v with
  | inl b => cases b <;> simp
  | inr x => simp

/-- In `block g`, each outer end has arc sum `1` and each interior vertex has arc sum `2`. -/
theorem block_degree [Fintype E] [DecidableEq V] {g : E → Ends V × Ends V}
    (hg : ∀ u : Ends V, (∑ e : E, if (g e).1 = u then 1 else 0 : ℕ) =
      Sum.elim (fun _ => 1) (fun _ => 2) u)
    (v : Ends (Children r V)) :
    (∑ e : Bundle r E, if (block g e).1 = v then 1 else 0 : ℕ) =
      Sum.elim (fun _ => 1) (fun _ => 2) v := by
  rw [Fintype.sum_sum_type]
  change (∑ e : Step r, if (rows (fun i b => (i, Sum.inl b)) e).1 = v then 1 else 0 : ℕ) +
      (∑ p : Fin r × E, if (Sum.inr (p.1, (g p.2).1) : Ends (Children r V)) = v then 1 else 0) = _
  rw [rows_degree, Fintype.sum_prod_type]
  cases v with
  | inl b => simp
  | inr v =>
    rcases v with ⟨j, u⟩
    have hchild :
        (∑ i : Fin r, ∑ e : E,
          if (Sum.inr (i, (g e).1) : Ends (Children r V)) = Sum.inr (j, u) then 1 else 0 : ℕ) =
        Sum.elim (fun _ => 1) (fun _ => 2) u := by
      rw [Finset.sum_eq_single j]
      · simpa using hg u
      · intro i _ hij
        simp [hij]
      · simp
    rw [hchild]
    cases u with
    | inl c => cases c <;> simp [Finset.filter_eq']
    | inr w => simp

/-- In `wiring r k`, each outer end has arc sum `1` and each interior vertex has arc sum `2`. -/
theorem wiring_degree (r k : ℕ) (v : Ends (Inside r k)) :
    (∑ e : Wire r k, if (wiring r k e).1 = v then 1 else 0 : ℕ) =
      Sum.elim (fun _ => 1) (fun _ => 2) v := by
  induction k with
  | zero =>
    change (∑ e : Step r, if (rows (fun i _ => i) e).1 = v then 1 else 0 : ℕ) = _
    rw [rows_degree]
    cases v with
    | inl _ => rfl
    | inr x => simp
  | succ k ih =>
    change (∑ e : Bundle r (Wire r k),
      if (block (wiring r k) e).1 = v then 1 else 0 : ℕ) = _
    exact block_degree (g := wiring r k) ih v

/-- In `ring g`, each vertex has arc sum `2`. -/
theorem ring_degree [NeZero r] [Fintype E] [DecidableEq V] {g : E → Ends V × Ends V}
    (hg : ∀ u : Ends V, (∑ e : E, if (g e).1 = u then 1 else 0 : ℕ) =
      Sum.elim (fun _ => 1) (fun _ => 2) u)
    (v : Children r V) :
    (∑ e : TopBundle r E, if (ring g e).1 = v then 1 else 0 : ℕ) = 2 := by
  rcases v with ⟨j, u⟩
  rw [Fintype.sum_sum_type]
  change (∑ p : RingStep r,
        if (orient p.1 (p.2, Sum.inl p.1) (p.2 + 1, Sum.inl p.1) : Children r V × Children r V).1 =
            (j, u) then 1 else 0 : ℕ) +
      (∑ p : Fin r × E, if (p.1, (g p.2).1) = (j, u) then 1 else 0) = 2
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type]
  simp only [orient, ↓reduceIte, Bool.false_eq_true]
  have hchild :
      (∑ i : Fin r, ∑ e : E, if (i, (g e).1) = (j, u) then 1 else 0 : ℕ) =
      Sum.elim (fun _ => 1) (fun _ => 2) u := by
    rw [Finset.sum_eq_single j]
    · simpa using hg u
    · intro i _ hij
      simp [hij]
    · simp
  rw [hchild]
  cases u with
  | inl c =>
    cases c with
    | false => simp
    | true =>
      have hsucc : (∑ i : Fin r, if i + 1 = j then 1 else 0 : ℕ) = 1 := by
        rw [Finset.sum_eq_single (j - 1)]
        · simp
        · intro i _ hi
          have hne : i + 1 ≠ j := fun h => hi (eq_sub_iff_add_eq.mpr h)
          simp [hne]
        · simp
      simp [hsucc]
  | inr w => simp

/-- Each vertex in `network r k` has arc sum `2`. -/
theorem network_degree_sum {r : ℕ} [NeZero r] (k : ℕ) [DecidableEq (Vertex r k)]
    (v : Vertex r k) :
    (∑ e : Arc r k, if (network r k e).1 = v then 1 else 0 : ℕ) = 2 := by
  have h := ring_degree (g := wiring r k) (wiring_degree r k) v
  convert h using 1
  congr 1
  funext e
  congr 1

/-- The subset of arcs in `network r k` with start `v` has cardinality `2`. -/
theorem network_degree_filter {r : ℕ} [NeZero r] (k : ℕ) [DecidableEq (Vertex r k)]
    (v : Vertex r k) :
    (Finset.univ.filter (fun e : Arc r k => (network r k e).1 = v)).card = 2 := by
  rw [Finset.card_filter]
  exact network_degree_sum k v

/-- The subtype of arcs in `network r k` with start `v` has cardinality `2`. -/
theorem network_degree {r : ℕ} [NeZero r] (k : ℕ) [DecidableEq (Vertex r k)] (v : Vertex r k) :
    Fintype.card {e : Arc r k // (network r k e).1 = v} = 2 := by
  rw [Fintype.card_subtype]
  exact network_degree_filter k v

#print axioms network_degree
#print axioms network_degree_sum
#print axioms network_degree_filter

end DirectedGap
