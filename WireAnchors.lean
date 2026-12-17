import DirectedNetwork

namespace DirectedGap

open Finset

noncomputable section

/-- Embed one wire endpoint in the next level. -/
def anchor (r : ℕ) : (k : ℕ) → Ends (Inside r k) → Ends (Inside r (k + 1))
  | 0, .inl b => .inl b
  | 0, .inr i => .inr (i, .inl false)
  | _ + 1, .inl b => .inl b
  | k + 1, .inr (i, u) => .inr (i, anchor r k u)

/-- Embed one city in the next level. -/
def cityAnchor (r k : ℕ) (v : Vertex r k) : Vertex r (k + 1) :=
  (v.1, anchor r k v.2)

@[simp] theorem anchor_inl (r k : ℕ) (b : Bool) :
    anchor r k (.inl b) = .inl b := by
  cases k <;> rfl

@[simp] theorem anchor_zero_inr (r : ℕ) (i : Fin r) :
    anchor r 0 (.inr i) = .inr (i, .inl false) := rfl

@[simp] theorem anchor_succ_inr (r k : ℕ) (i : Fin r) (u : Ends (Inside r k)) :
    anchor r (k + 1) (.inr (i, u)) = .inr (i, anchor r k u) := rfl

private def left {V : Type} {r : ℕ} (f : Fin r → V) : Fin (r + 1) → Ends V :=
  Fin.cons (.inl false) (fun j ↦ .inr (f j))

private def right {V : Type} {r : ℕ} (f : Fin r → V) : Fin (r + 1) → Ends V :=
  Fin.snoc (fun j ↦ .inr (f j)) (.inl true)

private theorem anchor_zero_cons (r : ℕ) (i : Fin (r + 1)) :
    anchor r 0 (left (fun j : Fin r ↦ j) i) =
      left (fun j : Fin r ↦ ((j, Sum.inl false) : Children r (Fin r))) i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [left]

private theorem anchor_zero_snoc (r : ℕ) (i : Fin (r + 1)) :
    anchor r 0 (right (fun j : Fin r ↦ j) i) =
      right (fun j : Fin r ↦ ((j, Sum.inl false) : Children r (Fin r))) i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [right]

private theorem anchor_succ_cons (r k : ℕ) (b : Bool) (i : Fin (r + 1)) :
    anchor r (k + 1) (left (fun j : Fin r ↦
      ((j, Sum.inl b) : Children r (Inside r k))) i) =
      left (fun j : Fin r ↦ ((j, Sum.inl b) : Children r (Inside r (k + 1)))) i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [left]

private theorem anchor_succ_snoc (r k : ℕ) (b : Bool) (i : Fin (r + 1)) :
    anchor r (k + 1) (right (fun j : Fin r ↦
      ((j, Sum.inl b) : Children r (Inside r k))) i) =
      right (fun j : Fin r ↦ ((j, Sum.inl b) : Children r (Inside r (k + 1)))) i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [right]

private theorem chain_cost {V : Type} (c : V → V → ℝ)
    (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∀ (n : ℕ) (p : Fin (n + 1) → V),
      c (p 0) (p (Fin.last n)) ≤ ∑ i : Fin n, c (p i.castSucc) (p i.succ) := by
  intro n
  induction n with
  | zero =>
      intro p
      simpa using le_of_eq (h0 (p 0))
  | succ n ih =>
      intro p
      calc
        c (p 0) (p (Fin.last (n + 1))) ≤
            c (p 0) (p 1) + c (p 1) (p (Fin.last (n + 1))) := htri _ _ _
        _ ≤ c (p 0) (p 1) + ∑ i : Fin n, c (p i.succ.castSucc) (p i.succ.succ) := by
          gcongr
          simpa using ih (fun i ↦ p i.succ)
        _ = ∑ i : Fin (n + 1), c (p i.castSucc) (p i.succ) := by
          rw [Fin.sum_univ_succ]
          rfl

private def rowPoint {V : Type} {r : ℕ} (pin : Fin r → Bool → V)
    (b : Bool) (j : Fin (r + 2)) : Ends V :=
  let p : Fin (r + 2) → Ends V :=
    Fin.cons (.inl false) (Fin.snoc (fun i ↦ .inr (pin i b)) (.inl true))
  if b = true then p j.rev else p j

private theorem rows_ends {V : Type} {r : ℕ} (pin : Fin r → Bool → V)
    (c : Ends V → Ends V → ℝ) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) (B : ℝ)
    (he : ∀ e : Step r, c (rows pin e).1 (rows pin e).2 ≤ B) (b : Bool) :
    c (.inl b) (.inl (!b)) ≤ (r + 1) * B := by
  have hpath := chain_cost c h0 htri (r + 1) (rowPoint pin b)
  have hstart : rowPoint pin b 0 = .inl b := by
    cases b <;> simp [rowPoint, Fin.rev_zero, Fin.cons_snoc_eq_snoc_cons]
  have hlast : rowPoint pin b (Fin.last (r + 1)) = .inl (!b) := by
    cases b <;> simp [rowPoint, Fin.rev_last, Fin.cons_snoc_eq_snoc_cons]
  rw [hstart, hlast] at hpath
  calc
    c (.inl b) (.inl (!b)) ≤
        ∑ i : Fin (r + 1), c (rowPoint pin b i.castSucc) (rowPoint pin b i.succ) := hpath
    _ ≤ ∑ _i : Fin (r + 1), B := by
      apply sum_le_sum
      intro i _
      cases hb : b
      · simpa [rowPoint, rows, orient, hb, Fin.cons_snoc_eq_snoc_cons] using he (b, i)
      · simpa [rowPoint, rows, orient, hb, Fin.rev_castSucc, Fin.rev_succ,
          Fin.cons_snoc_eq_snoc_cons] using
          he (b, i.rev)
    _ = (r + 1) * B := by simp

/-- The two directed rows give a distance limit between the wire terminals. -/
theorem wire_ends {r : ℕ} [NeZero r] (_hr : 6 ≤ r) (k : ℕ)
    (c : Ends (Inside r k) → Ends (Inside r k) → ℝ)
    (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (he : ∀ e, c (wiring r k e).1 (wiring r k e).2 ≤ weight r k e) (b : Bool) :
    c (.inl b) (.inl (!b)) ≤ (r + 1) * (r : ℝ) ^ k := by
  induction k with
  | zero =>
      have he' : ∀ e : Step r,
          c (rows (fun i _ ↦ i) e).1 (rows (fun i _ ↦ i) e).2 ≤ 1 := by
        intro e
        have h := he e
        rw [show wiring r 0 = rows (fun i _ ↦ i) from rfl,
          show weight r 0 = fun _ ↦ 1 from rfl] at h
        norm_num at h
        exact h
      simpa [wiring, weight] using
        rows_ends (fun i _ ↦ i) c h0 htri 1 he' b
  | succ k _ =>
      have he' : ∀ e : Step r,
          c (rows (fun i b ↦ (i, Sum.inl b)) e).1
            (rows (fun i b ↦ (i, Sum.inl b)) e).2 ≤ (r : ℝ) ^ (k + 1) := by
        intro e
        have h := he (Sum.inl e)
        rw [show wiring r (k + 1) = block (wiring r k) from rfl,
          show weight r (k + 1) (Sum.inl e) = r ^ (k + 1) from rfl] at h
        norm_num [block] at h
        exact h
      simpa [wiring, weight] using
        rows_ends (fun i b ↦ (i, Sum.inl b)) c h0 htri ((r : ℝ) ^ (k + 1))
          he' b

private theorem wire_anchor_cost {r : ℕ} [NeZero r] (hr : 6 ≤ r) :
    ∀ (k : ℕ) (c : Ends (Inside r (k + 1)) → Ends (Inside r (k + 1)) → ℝ),
      (∀ u, c u u = 0) → (∀ u v w, c u w ≤ c u v + c v w) →
      (∀ e, c (wiring r (k + 1) e).1 (wiring r (k + 1) e).2 ≤ weight r (k + 1) e) →
      (∑ e, c (anchor r k (wiring r k e).1) (anchor r k (wiring r k e).2)) ≤
        (r : ℝ) * ∑ e, (weight r k e : ℝ) + 2 * (r : ℝ) ^ (k + 1) * (r + 1) := by
  intro k
  induction k with
  | zero =>
      intro c h0 htri he
      let old : Step r → Ends (Fin r) × Ends (Fin r) := rows (fun i _ ↦ i)
      let new : Step r → Ends (Children r (Fin r)) × Ends (Children r (Fin r)) :=
        rows (fun i b ↦ (i, Sum.inl b))
      have htop (e : Step r) : c (new e).1 (new e).2 ≤ r := by
        have h := he (Sum.inl e)
        rw [show wiring r 1 = block (wiring r 0) from rfl,
          show weight r 1 (Sum.inl e) = r ^ (0 + 1) from rfl] at h
        norm_num [block, new] at h
        exact h
      have hswitch (i : Fin r) (b : Bool) :
          c (.inr (i, Sum.inl b)) (.inr (i, Sum.inl (!b))) ≤ r + 1 := by
        let ci : Ends (Fin r) → Ends (Fin r) → ℝ :=
          fun u v ↦ c (.inr (i, u)) (.inr (i, v))
        have hw := wire_ends hr 0 ci (fun u ↦ h0 _) (fun u v w ↦ htri _ _ _)
          (fun e ↦ by
            have h := he (Sum.inr (i, e))
            rw [show wiring r 1 = block (wiring r 0) from rfl,
              show weight r 1 (Sum.inr (i, e)) = weight r 0 e from rfl] at h
            simpa [block, ci] using h) b
        simpa [ci] using hw
      have hright : (∑ i : Fin (r + 1),
          c (anchor r 0 (old (true, i)).1) (new (true, i)).1) ≤ r * (r + 1) := by
        rw [Fin.sum_univ_castSucc]
        have hsum : (∑ i : Fin r,
            c (Sum.inr (i, Sum.inl false)) (Sum.inr (i, Sum.inl true))) ≤
            ∑ _i : Fin r, ((r + 1 : ℕ) : ℝ) := by
          apply sum_le_sum
          intro i _
          simpa using hswitch i false
        simp [old, new, rows, orient, anchor, Fin.snoc_castSucc, h0]
        norm_num at hsum ⊢
        nlinarith [hsum]
      have hleft : (∑ i : Fin (r + 1),
          c (new (true, i)).2 (anchor r 0 (old (true, i)).2)) ≤ r * (r + 1) := by
        rw [Fin.sum_univ_succ]
        have hsum : (∑ i : Fin r,
            c (Sum.inr (i, Sum.inl true)) (Sum.inr (i, Sum.inl false))) ≤
            ∑ _i : Fin r, ((r + 1 : ℕ) : ℝ) := by
          apply sum_le_sum
          intro i _
          simpa using hswitch i true
        simp [old, new, rows, orient, anchor, Fin.cons_zero, Fin.cons_succ, h0]
        norm_num at hsum ⊢
        nlinarith [hsum]
      have hfalse : (∑ i : Fin (r + 1),
          c (anchor r 0 (old (false, i)).1) (anchor r 0 (old (false, i)).2)) ≤
          (r + 1) * r := by
        calc
          _ = ∑ i : Fin (r + 1), c (new (false, i)).1 (new (false, i)).2 := by
            apply sum_congr rfl
            intro i _
            simp only [old, new, rows, orient, Bool.false_eq_true, if_false]
            change c (anchor r 0 (left (fun j : Fin r ↦ j) i))
              (anchor r 0 (right (fun j : Fin r ↦ j) i)) =
                c (left (fun j : Fin r ↦ ((j, Sum.inl false) : Children r (Fin r))) i)
                  (right (fun j : Fin r ↦ ((j, Sum.inl false) : Children r (Fin r))) i)
            rw [anchor_zero_cons, anchor_zero_snoc]
          _ ≤ ∑ _i : Fin (r + 1), (r : ℝ) := by
            apply sum_le_sum
            intro i _
            exact htop (false, i)
          _ = (r + 1) * r := by simp
      have htrue : (∑ i : Fin (r + 1),
          c (anchor r 0 (old (true, i)).1) (anchor r 0 (old (true, i)).2)) ≤
          3 * r * (r + 1) := by
        have htopsum : (∑ i : Fin (r + 1),
            c (new (true, i)).1 (new (true, i)).2) ≤ (r + 1) * r := by
          calc
            _ ≤ ∑ _i : Fin (r + 1), (r : ℝ) := by
              apply sum_le_sum
              intro i _
              exact htop (true, i)
            _ = (r + 1) * r := by simp
        calc
          _ ≤ ∑ i : Fin (r + 1),
              (c (anchor r 0 (old (true, i)).1) (new (true, i)).1 +
                c (new (true, i)).1 (new (true, i)).2 +
                c (new (true, i)).2 (anchor r 0 (old (true, i)).2)) := by
            apply sum_le_sum
            intro i _
            linarith [htri (anchor r 0 (old (true, i)).1) (new (true, i)).1
              (anchor r 0 (old (true, i)).2),
              htri (new (true, i)).1 (new (true, i)).2
                (anchor r 0 (old (true, i)).2)]
          _ = (∑ i, c (anchor r 0 (old (true, i)).1) (new (true, i)).1) +
              (∑ i, c (new (true, i)).1 (new (true, i)).2) +
              ∑ i, c (new (true, i)).2 (anchor r 0 (old (true, i)).2) := by
            simp_rw [sum_add_distrib]
          _ ≤ r * (r + 1) + (r + 1) * r + r * (r + 1) := by
            exact add_le_add (add_le_add hright htopsum) hleft
          _ = 3 * r * (r + 1) := by ring
      have hweights : (∑ e : Step r, (weight r 0 e : ℝ)) = 2 * (r + 1) := by
        simp [weight, Fintype.sum_prod_type, Fintype.sum_bool]
      change (∑ e : Step r, c (anchor r 0 (old e).1) (anchor r 0 (old e).2)) ≤
        (r : ℝ) * ∑ e : Step r, (weight r 0 e : ℝ) + 2 * (r : ℝ) ^ 1 * (r + 1)
      rw [Fintype.sum_prod_type, Fintype.sum_bool, hweights]
      norm_num at hfalse htrue ⊢
      nlinarith
  | succ k ih =>
      intro c h0 htri he
      have htop : (∑ e : Step r,
          c (anchor r (k + 1) (wiring r (k + 1) (Sum.inl e)).1)
            (anchor r (k + 1) (wiring r (k + 1) (Sum.inl e)).2)) ≤
          2 * (r + 1) * (r : ℝ) ^ (k + 2) := by
        calc
          _ = ∑ e : Step r,
              c (wiring r (k + 2) (Sum.inl e)).1 (wiring r (k + 2) (Sum.inl e)).2 := by
                apply sum_congr rfl
                intro e _
                cases e with
                | mk b i =>
                  cases b
                  · simp only [wiring, block, rows, orient, Bool.false_eq_true, if_false]
                    change c (anchor r (k + 1) (left (fun j : Fin r ↦
                      ((j, Sum.inl false) : Children r (Inside r k))) i))
                        (anchor r (k + 1) (right (fun j : Fin r ↦
                          ((j, Sum.inl false) : Children r (Inside r k))) i)) =
                      c (left (fun j : Fin r ↦
                        ((j, Sum.inl false) : Children r (Inside r (k + 1)))) i)
                          (right (fun j : Fin r ↦
                            ((j, Sum.inl false) : Children r (Inside r (k + 1)))) i)
                    rw [anchor_succ_cons, anchor_succ_snoc]
                  · simp only [wiring, block, rows, orient, if_true]
                    change c (anchor r (k + 1) (right (fun j : Fin r ↦
                      ((j, Sum.inl true) : Children r (Inside r k))) i))
                        (anchor r (k + 1) (left (fun j : Fin r ↦
                          ((j, Sum.inl true) : Children r (Inside r k))) i)) =
                      c (right (fun j : Fin r ↦
                        ((j, Sum.inl true) : Children r (Inside r (k + 1)))) i)
                          (left (fun j : Fin r ↦
                            ((j, Sum.inl true) : Children r (Inside r (k + 1)))) i)
                    rw [anchor_succ_snoc, anchor_succ_cons]
          _ ≤ ∑ _e : Step r, ((r : ℝ) ^ (k + 2)) := by
            apply sum_le_sum
            intro e _
            have h := he (Sum.inl e)
            rw [show weight r (k + 2) (Sum.inl e) = r ^ (k + 2) from rfl] at h
            exact_mod_cast h
          _ = 2 * (r + 1) * (r : ℝ) ^ (k + 2) := by
            simp [Fintype.sum_prod_type, Fintype.sum_bool]
      have hchild : ∀ i : Fin r,
          (∑ e : Wire r k,
            c (anchor r (k + 1) (wiring r (k + 1) (Sum.inr (i, e))).1)
              (anchor r (k + 1) (wiring r (k + 1) (Sum.inr (i, e))).2)) ≤
            (r : ℝ) * ∑ e, (weight r k e : ℝ) +
              2 * (r : ℝ) ^ (k + 1) * (r + 1) := by
        intro i
        let ci : Ends (Inside r (k + 1)) → Ends (Inside r (k + 1)) → ℝ :=
          fun u v ↦ c (.inr (i, u)) (.inr (i, v))
        apply ih ci
        · intro u
          exact h0 _
        · intro u v w
          exact htri _ _ _
        · intro e
          have h := he (Sum.inr (i, e))
          rw [show wiring r (k + 2) = block (wiring r (k + 1)) from rfl,
            show weight r (k + 2) (Sum.inr (i, e)) = weight r (k + 1) e from rfl] at h
          simpa [block, ci] using h
      have hchildren : (∑ p : Fin r × Wire r k,
          c (anchor r (k + 1) (block (wiring r k) (Sum.inr p)).1)
            (anchor r (k + 1) (block (wiring r k) (Sum.inr p)).2)) ≤
          ∑ i : Fin r, ((r : ℝ) * ∑ e, (weight r k e : ℝ) +
            2 * (r : ℝ) ^ (k + 1) * (r + 1)) := by
        rw [Fintype.sum_prod_type]
        apply sum_le_sum
        intro i _
        exact hchild i
      have hweightSum : (∑ e : Wire r (k + 1), (weight r (k + 1) e : ℝ)) =
          2 * (r + 1) * (r : ℝ) ^ (k + 1) +
            r * ∑ e : Wire r k, (weight r k e : ℝ) := by
        change (∑ e : Bundle r (Wire r k), (weight r (k + 1) e : ℝ)) = _
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp [weight, Fintype.sum_prod_type, Fintype.sum_bool]
        ring
      change (∑ e : Bundle r (Wire r k),
          c (anchor r (k + 1) (block (wiring r k) e).1)
            (anchor r (k + 1) (block (wiring r k) e).2)) ≤
        (r : ℝ) * ∑ e : Wire r (k + 1), (weight r (k + 1) e : ℝ) +
          2 * (r : ℝ) ^ (k + 2) * (r + 1)
      rw [Fintype.sum_sum_type]
      calc
        _ ≤ 2 * (r + 1) * (r : ℝ) ^ (k + 2) +
            ∑ i : Fin r, ((r : ℝ) * ∑ e, (weight r k e : ℝ) +
              2 * (r : ℝ) ^ (k + 1) * (r + 1)) := by
          gcongr
          exact htop
        _ = (r : ℝ) * ∑ e : Wire r (k + 1), (weight r (k + 1) e : ℝ) +
            2 * (r : ℝ) ^ (k + 2) * (r + 1) := by
          rw [hweightSum]
          simp [pow_succ]
          ring

/-- This theorem gives the anchor-arc cost limit for two adjacent network levels. -/
theorem anchor_cost {r : ℕ} [NeZero r] (hr : 6 ≤ r) (k : ℕ)
    (c : Vertex r (k + 1) → Vertex r (k + 1) → ℝ)
    (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (he : ∀ e, c (network r (k + 1) e).1 (network r (k + 1) e).2 ≤
      length r (k + 1) e) :
    (∑ e, c (cityAnchor r k (network r k e).1) (cityAnchor r k (network r k e).2)) ≤
      (r : ℝ) * (∑ e, (length r k e : ℝ)) +
        2 * (r : ℝ) ^ (k + 2) * (r + 1) := by
  have htop : (∑ e : RingStep r,
      c (cityAnchor r k (network r k (Sum.inl e)).1)
        (cityAnchor r k (network r k (Sum.inl e)).2)) ≤
      2 * r * (r : ℝ) ^ (k + 2) := by
    calc
      _ = ∑ e : RingStep r,
          c (network r (k + 1) (Sum.inl e)).1 (network r (k + 1) (Sum.inl e)).2 := by
            apply sum_congr rfl
            intro e _
            cases e with
            | mk b i => cases b <;> simp [network, ring, orient, cityAnchor]
      _ ≤ ∑ _e : RingStep r, ((r : ℝ) ^ (k + 2)) := by
        apply sum_le_sum
        intro e _
        have h := he (Sum.inl e)
        rw [show length r (k + 1) (Sum.inl e) = r ^ (k + 2) from rfl] at h
        exact_mod_cast h
      _ = 2 * r * (r : ℝ) ^ (k + 2) := by
        simp [Fintype.sum_prod_type, Fintype.sum_bool]
  have hchild : ∀ i : Fin r,
      (∑ e : Wire r k,
        c (cityAnchor r k (network r k (Sum.inr (i, e))).1)
          (cityAnchor r k (network r k (Sum.inr (i, e))).2)) ≤
        (r : ℝ) * ∑ e, (weight r k e : ℝ) +
          2 * (r : ℝ) ^ (k + 1) * (r + 1) := by
    intro i
    let ci : Ends (Inside r (k + 1)) → Ends (Inside r (k + 1)) → ℝ :=
      fun u v ↦ c (i, u) (i, v)
    apply wire_anchor_cost hr k ci
    · intro u
      exact h0 _
    · intro u v w
      exact htri _ _ _
    · intro e
      have h := he (Sum.inr (i, e))
      change c (i, (wiring r (k + 1) e).1) (i, (wiring r (k + 1) e).2) ≤
        (weight r (k + 1) e : ℝ) at h
      simpa [ci] using h
  have hchildren : (∑ p : Fin r × Wire r k,
      c (cityAnchor r k (network r k (Sum.inr p)).1)
        (cityAnchor r k (network r k (Sum.inr p)).2)) ≤
      ∑ i : Fin r, ((r : ℝ) * ∑ e, (weight r k e : ℝ) +
        2 * (r : ℝ) ^ (k + 1) * (r + 1)) := by
    rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro i _
    exact hchild i
  have hlength : (∑ e : Arc r k, (length r k e : ℝ)) =
      2 * r * (r : ℝ) ^ (k + 1) +
        r * ∑ e : Wire r k, (weight r k e : ℝ) := by
    change (∑ e : RingStep r ⊕ (Fin r × Wire r k), (length r k e : ℝ)) = _
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [length, Fintype.sum_prod_type, Fintype.sum_bool]
    ring
  change (∑ e : RingStep r ⊕ (Fin r × Wire r k),
      c (cityAnchor r k (network r k e).1) (cityAnchor r k (network r k e).2)) ≤ _
  rw [Fintype.sum_sum_type]
  calc
    _ ≤ 2 * r * (r : ℝ) ^ (k + 2) +
        ∑ i : Fin r, ((r : ℝ) * ∑ e, (weight r k e : ℝ) +
          2 * (r : ℝ) ^ (k + 1) * (r + 1)) := add_le_add htop hchildren
    _ = (r : ℝ) * (∑ e, (length r k e : ℝ)) +
        2 * (r : ℝ) ^ (k + 2) * (r + 1) := by
      rw [hlength]
      simp [pow_succ]
      ring

#print axioms wire_ends
#print axioms anchor_cost

end

end DirectedGap
