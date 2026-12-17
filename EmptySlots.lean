import DirectedNetwork

/-!
# Empty Slot Limits

Two empty row slots give a cut with zero variation.
-/

namespace DirectedGap

open Finset

/-- Each nonconstant cut with equal outer colors has a minimum variation of two. -/
def Filled {V E : Type} [Fintype E] (g : E → Ends V × Ends V) (w : E → ℕ) : Prop :=
  ∀ x : Ends V → Bool, x (.inl false) = x (.inl true) →
    (∃ u v, x u ≠ x v) → 2 ≤ variation g w x

private theorem block_restrict_variation {V E : Type} [Fintype E] [Fintype V]
    {r : ℕ} (g : E → Ends V × Ends V) (w : Bundle r E → ℕ)
    (i : Fin r) (x : Ends V → Bool) (hend : x (.inl false) = x (.inl true)) :
    variation (block g) w (fun u => match u with
      | .inl _ => x (.inl false)
      | .inr (j,v) => if j = i then x v else x (.inl false)) =
      variation g (fun e => w (.inr (i,e))) x := by
  classical
  let X : Ends (Children r V) → Bool := fun u => match u with
    | .inl _ => x (.inl false)
    | .inr (j,v) => if j = i then x v else x (.inl false)
  have hterminal (j : Fin r) (b : Bool) : X (.inr (j,.inl b)) = x (.inl false) := by
    dsimp [X]
    split_ifs with h
    · subst j
      cases b <;> simp_all
    · rfl
  have hrow (e : Step r) : X ((block g (.inl e)).1) = X ((block g (.inl e)).2) := by
    rcases e with ⟨b,j⟩
    have hcons (q : Fin (r+1)) :
        X ((Fin.cons (.inl false) (fun k : Fin r => .inr (k,.inl b)) :
          Fin (r+1) → Ends (Children r V)) q) = x (.inl false) := by
      refine Fin.cases ?_ (fun k => ?_) q
      · rfl
      · simpa using hterminal k b
    have hsnoc (q : Fin (r+1)) :
        X ((Fin.snoc (fun k : Fin r => .inr (k,.inl b)) (.inl true) :
          Fin (r+1) → Ends (Children r V)) q) = x (.inl false) := by
      refine Fin.lastCases ?_ (fun k => ?_) q
      · rw [Fin.snoc_last]
      · simpa using hterminal k b
    unfold block rows orient
    dsimp only
    split <;> simp_all
  unfold variation
  rw [Fintype.sum_sum_type]
  have htop :
      (∑ e : Step r, if X ((block g (.inl e)).1) ≠ X ((block g (.inl e)).2)
        then w (.inl e) else 0) = 0 := by
    exact sum_eq_zero fun e _ => if_neg (by simpa using hrow e)
  change
    (∑ e : Step r, if X ((block g (.inl e)).1) ≠ X ((block g (.inl e)).2)
      then w (.inl e) else 0) +
      (∑ e : Fin r × E, if X ((block g (.inr e)).1) ≠ X ((block g (.inr e)).2)
        then w (.inr e) else 0) = _
  rw [htop, zero_add, Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · simp [block, X]
  · intro j _ hji
    simp [block, X, hji]
  · intro hi
    exact (hi (mem_univ i)).elim

/-- A filled block gives a filled network in each child. -/
theorem Filled.block_child {V E : Type} [Fintype E] [Fintype V]
    {r : ℕ} {g : E → Ends V × Ends V} {w : Bundle r E → ℕ}
    (h : Filled (block g) w) (i : Fin r) :
    Filled g (fun e => w (.inr (i,e))) := by
  intro x hend hnonconst
  let X : Ends (Children r V) → Bool := fun u => match u with
    | .inl _ => x (.inl false)
    | .inr (j,v) => if j = i then x v else x (.inl false)
  have hXend : X (.inl false) = X (.inl true) := rfl
  obtain ⟨u,v,huv⟩ := hnonconst
  have hXnonconst : ∃ u v, X u ≠ X v := by
    exact ⟨.inr (i,u), .inr (i,v), by simpa [X] using huv⟩
  have hcut := h X hXend hXnonconst
  rwa [block_restrict_variation g w i x hend] at hcut

private theorem ring_restrict_variation {V E : Type} [Fintype E] [Fintype V]
    {r : ℕ} [NeZero r] (g : E → Ends V × Ends V) (w : TopBundle r E → ℕ)
    (i : Fin r) (x : Ends V → Bool) (hend : x (.inl false) = x (.inl true)) :
    variation (ring g) w (fun p => if p.1 = i then x p.2 else x (.inl false)) =
      variation g (fun e => w (.inr (i,e))) x := by
  classical
  let X : Children r V → Bool := fun p => if p.1 = i then x p.2 else x (.inl false)
  have hterminal (j : Fin r) (b : Bool) : X (j,.inl b) = x (.inl false) := by
    dsimp [X]
    split_ifs with h
    · subst j
      cases b <;> simp_all
    · rfl
  have hrow (e : RingStep r) : X ((ring g (.inl e)).1) = X ((ring g (.inl e)).2) := by
    rcases e with ⟨b,j⟩
    change X ((orient b (j,.inl b) (j+1,.inl b)).1) =
      X ((orient b (j,.inl b) (j+1,.inl b)).2)
    unfold orient
    split <;> simp only [hterminal]
  unfold variation
  rw [Fintype.sum_sum_type]
  have htop :
      (∑ e : RingStep r, if X ((ring g (.inl e)).1) ≠ X ((ring g (.inl e)).2)
        then w (.inl e) else 0) = 0 := by
    exact sum_eq_zero fun e _ => if_neg (by simpa using hrow e)
  change
    (∑ e : RingStep r, if X ((ring g (.inl e)).1) ≠ X ((ring g (.inl e)).2)
      then w (.inl e) else 0) +
      (∑ e : Fin r × E, if X ((ring g (.inr e)).1) ≠ X ((ring g (.inr e)).2)
        then w (.inr e) else 0) = _
  rw [htop, zero_add, Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · simp [ring, X]
  · intro j _ hji
    simp [ring, X, hji]
  · intro hi
    exact (hi (mem_univ i)).elim

/-- A spanning ring gives a filled network in each child. -/
theorem Spanning.ring_child {V E : Type} [Fintype E] [Fintype V]
    {r : ℕ} [NeZero r] {g : E → Ends V × Ends V} {w : TopBundle r E → ℕ}
    (h : Spanning (ring g) w) (i : Fin r) :
    Filled g (fun e => w (.inr (i,e))) := by
  intro x hend hnonconst
  let X : Children r V → Bool := fun p => if p.1 = i then x p.2 else x (.inl false)
  obtain ⟨u,v,huv⟩ := hnonconst
  have hXnonconst : ∃ u v, X u ≠ X v := by
    exact ⟨(i,u), (i,v), by simpa [X] using huv⟩
  have hcut := h.2 X hXnonconst
  rwa [ring_restrict_variation g w i x hend] at hcut

private def intervalColor {r : ℕ} (i j : Fin (r+1)) (k : Fin r) : Bool :=
  decide (i.val ≤ k.val ∧ k.val < j.val)

private theorem interval_change {r : ℕ} {i j : Fin (r+1)} (hij : i < j)
    (q : Fin (r+1)) :
    (Fin.cons false (intervalColor i j) : Fin (r+1) → Bool) q ≠
      (Fin.snoc (intervalColor i j) false : Fin (r+1) → Bool) q ↔ q = i ∨ q = j := by
  have hj := j.isLt
  have hleft : (Fin.cons false (intervalColor i j) : Fin (r+1) → Bool) q =
      decide (i.val < q.val ∧ q.val ≤ j.val) := by
    refine Fin.cases ?_ (fun k => ?_) q
    · simp
    · simp only [Fin.cons_succ, intervalColor, Fin.val_succ]
      by_cases h1 : i.val ≤ k.val ∧ k.val < j.val <;>
        by_cases h2 : i.val < k.val + 1 ∧ k.val + 1 ≤ j.val <;>
        simp [h1, h2] <;> omega
  have hright : (Fin.snoc (intervalColor i j) false : Fin (r+1) → Bool) q =
      decide (i.val ≤ q.val ∧ q.val < j.val) := by
    refine Fin.lastCases ?_ (fun k => ?_) q
    · rw [Fin.snoc_last]
      simp
      omega
    · simp [intervalColor]
  constructor
  · intro h
    by_contra hn
    have hqi : q ≠ i := fun he => hn (Or.inl he)
    have hqj : q ≠ j := fun he => hn (Or.inr he)
    apply h
    rw [hleft, hright, decide_eq_decide]
    constructor <;> intro hp <;> constructor <;> omega
  · rintro (rfl | rfl)
    · rw [hleft, hright]
      simp
      omega
    · rw [hleft, hright]
      simp
      omega

private theorem row_interval_variation {r : ℕ} (w : Step r → ℕ)
    {i j : Fin (r+1)} (hij : i < j) :
    variation (rows (fun i _ => i)) w (fun u => match u with
      | .inl _ => false
      | .inr k => intervalColor i j k) =
      w (false,i) + w (true,i) + w (false,j) + w (true,j) := by
  classical
  let X : Ends (Fin r) → Bool := fun u => match u with
    | .inl _ => false
    | .inr k => intervalColor i j k
  have hcons (q : Fin (r+1)) :
      X ((Fin.cons (.inl false) (fun k : Fin r => .inr k) :
        Fin (r+1) → Ends (Fin r)) q) =
        (Fin.cons false (intervalColor i j) : Fin (r+1) → Bool) q := by
    refine Fin.cases ?_ (fun k => ?_) q <;> simp [X]
  have hsnoc (q : Fin (r+1)) :
      X ((Fin.snoc (fun k : Fin r => .inr k) (.inl true) :
        Fin (r+1) → Ends (Fin r)) q) =
        (Fin.snoc (intervalColor i j) false : Fin (r+1) → Bool) q := by
    refine Fin.lastCases ?_ (fun k => ?_) q <;> simp [X]
  have hedge (b : Bool) (q : Fin (r+1)) :
      X ((rows (fun i _ => i) (b,q)).1) ≠ X ((rows (fun i _ => i) (b,q)).2) ↔
        q = i ∨ q = j := by
    unfold rows orient
    dsimp only
    split <;> rw [hcons, hsnoc] <;> simpa [ne_comm] using interval_change hij q
  have hsum (b : Bool) :
      (∑ q : Fin (r+1), if q = i ∨ q = j then w (b,q) else 0) =
        w (b,i) + w (b,j) := by
    calc
      _ = ∑ q : Fin (r+1),
          ((if q = i then w (b,q) else 0) + (if q = j then w (b,q) else 0)) := by
        apply sum_congr rfl
        intro q _
        by_cases qi : q = i
        · subst q
          simp [hij.ne]
        · by_cases qj : q = j
          · subst q
            simp [qi, hij.ne]
          · simp [qi, qj]
      _ = _ := by rw [sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']
  unfold variation
  change ∑ e : Step r,
    (if X ((rows (fun i _ => i) e).1) ≠ X ((rows (fun i _ => i) e).2)
      then w e else 0) = _
  rw [Fintype.sum_prod_type]
  simp_rw [hedge, hsum]
  simp
  omega

private theorem rows_empty_slots_of_lt {r : ℕ} {w : Step r → ℕ}
    (h : Filled (rows (fun i _ => i)) w) {i j : Fin (r+1)} (hij : i < j)
    (hi : w (false,i) + w (true,i) = 0)
    (hj : w (false,j) + w (true,j) = 0) : False := by
  let X : Ends (Fin r) → Bool := fun u => match u with
    | .inl _ => false
    | .inr k => intervalColor i j k
  have hends : X (.inl false) = X (.inl true) := rfl
  let k : Fin r := ⟨i.val, by have := j.isLt; omega⟩
  have hnonconst : ∃ u v, X u ≠ X v := by
    refine ⟨.inl false, .inr k, ?_⟩
    simp [X, intervalColor, k]
    omega
  have hcut := h X hends hnonconst
  rw [row_interval_variation w hij] at hcut
  omega

/-- Two zero-capacity slots in a filled leaf are equal. -/
theorem Filled.rows_empty_slots {r : ℕ} {w : Step r → ℕ}
    (h : Filled (rows (fun i _ => i)) w) (i j : Fin (r+1))
    (hi : w (false,i) + w (true,i) = 0)
    (hj : w (false,j) + w (true,j) = 0) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact rows_empty_slots_of_lt h hij hi hj
  · exact rows_empty_slots_of_lt h hji hj hi

private theorem block_interval_variation {V E : Type} [Fintype E] [Fintype V]
    {r : ℕ} (g : E → Ends V × Ends V) (w : Bundle r E → ℕ)
    {i j : Fin (r+1)} (hij : i < j) :
    variation (block g) w (fun u => match u with
      | .inl _ => false
      | .inr (k,_) => intervalColor i j k) =
      w (.inl (false,i)) + w (.inl (true,i)) +
        w (.inl (false,j)) + w (.inl (true,j)) := by
  classical
  let X : Ends (Children r V) → Bool := fun u => match u with
    | .inl _ => false
    | .inr (k,_) => intervalColor i j k
  have hcons (b : Bool) (q : Fin (r+1)) :
      X ((Fin.cons (.inl false) (fun k : Fin r => .inr (k,.inl b)) :
        Fin (r+1) → Ends (Children r V)) q) =
        (Fin.cons false (intervalColor i j) : Fin (r+1) → Bool) q := by
    refine Fin.cases ?_ (fun k => ?_) q <;> simp [X]
  have hsnoc (b : Bool) (q : Fin (r+1)) :
      X ((Fin.snoc (fun k : Fin r => .inr (k,.inl b)) (.inl true) :
        Fin (r+1) → Ends (Children r V)) q) =
        (Fin.snoc (intervalColor i j) false : Fin (r+1) → Bool) q := by
    refine Fin.lastCases ?_ (fun k => ?_) q <;> simp [X]
  have hedge (b : Bool) (q : Fin (r+1)) :
      X ((block g (.inl (b,q))).1) ≠ X ((block g (.inl (b,q))).2) ↔
        q = i ∨ q = j := by
    unfold block rows orient
    dsimp only
    split <;> rw [hcons, hsnoc] <;> simpa [ne_comm] using interval_change hij q
  have hsum (b : Bool) :
      (∑ q : Fin (r+1), if q = i ∨ q = j then w (.inl (b,q)) else 0) =
        w (.inl (b,i)) + w (.inl (b,j)) := by
    calc
      _ = ∑ q : Fin (r+1),
          ((if q = i then w (.inl (b,q)) else 0) +
            (if q = j then w (.inl (b,q)) else 0)) := by
        apply sum_congr rfl
        intro q _
        by_cases qi : q = i
        · subst q
          simp [hij.ne]
        · by_cases qj : q = j
          · subst q
            simp [qi, hij.ne]
          · simp [qi, qj]
      _ = _ := by rw [sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']
  unfold variation
  rw [Fintype.sum_sum_type]
  change
    (∑ e : Step r, if X ((block g (.inl e)).1) ≠ X ((block g (.inl e)).2)
      then w (.inl e) else 0) +
      (∑ e : Fin r × E, if X ((block g (.inr e)).1) ≠ X ((block g (.inr e)).2)
        then w (.inr e) else 0) = _
  have hinter :
      (∑ e : Fin r × E, if X ((block g (.inr e)).1) ≠ X ((block g (.inr e)).2)
        then w (.inr e) else 0) = 0 := by
    apply sum_eq_zero
    rintro ⟨k,e⟩ _
    simp [block, X]
  rw [hinter, add_zero, Fintype.sum_prod_type]
  simp_rw [hedge, hsum]
  simp
  omega

private theorem block_empty_slots_of_lt {V E : Type} [Fintype E] [Fintype V]
    {r : ℕ} {g : E → Ends V × Ends V} {w : Bundle r E → ℕ}
    (h : Filled (block g) w) {i j : Fin (r+1)} (hij : i < j)
    (hi : w (.inl (false,i)) + w (.inl (true,i)) = 0)
    (hj : w (.inl (false,j)) + w (.inl (true,j)) = 0) : False := by
  let X : Ends (Children r V) → Bool := fun u => match u with
    | .inl _ => false
    | .inr (k,_) => intervalColor i j k
  have hends : X (.inl false) = X (.inl true) := rfl
  let k : Fin r := ⟨i.val, by have := j.isLt; omega⟩
  have hnonconst : ∃ u v, X u ≠ X v := by
    refine ⟨.inl false, .inr (k,.inl false), ?_⟩
    simp [X, intervalColor, k]
    omega
  have hcut := h X hends hnonconst
  rw [block_interval_variation g w hij] at hcut
  omega

/-- Two zero-capacity top slots in a filled block are equal. -/
theorem Filled.block_empty_slots {V E : Type} [Fintype E] [Fintype V]
    {r : ℕ} {g : E → Ends V × Ends V} {w : Bundle r E → ℕ}
    (h : Filled (block g) w) (i j : Fin (r+1))
    (hi : w (.inl (false,i)) + w (.inl (true,i)) = 0)
    (hj : w (.inl (false,j)) + w (.inl (true,j)) = 0) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact block_empty_slots_of_lt h hij hi hj
  · exact block_empty_slots_of_lt h hji hj hi

private def ringColor {r : ℕ} (i j : Fin r) (k : Fin r) : Bool :=
  decide (i.val < k.val ∧ k.val ≤ j.val)

private theorem ring_change {r : ℕ} [NeZero r] {i j : Fin r} (hij : i < j)
    (q : Fin r) :
    ringColor i j q ≠ ringColor i j (q + 1) ↔ q = i ∨ q = j := by
  have hi := i.isLt
  have hj := j.isLt
  have hq := q.isLt
  have hr : 2 ≤ r := by omega
  have hone : (1 : Fin r).val = 1 := by
    change 1 % r = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hnext : (q + 1).val = if q.val + 1 = r then 0 else q.val + 1 := by
    rw [Fin.val_add_eq_ite, hone]
    split_ifs <;> omega
  constructor
  · intro h
    by_cases hb : q = i ∨ q = j
    · exact hb
    · exfalso
      have hqi : q ≠ i := fun e => hb (Or.inl e)
      have hqj : q ≠ j := fun e => hb (Or.inr e)
      apply h
      unfold ringColor
      rw [decide_eq_decide]
      rw [hnext]
      by_cases hw : q.val + 1 = r
      · rw [if_pos hw]
        constructor <;> intro hp
        · omega
        · omega
      · rw [if_neg hw]
        constructor <;> intro hp <;> constructor <;> omega
  · rintro (rfl | rfl)
    · unfold ringColor
      rw [hnext]
      split_ifs <;> simp <;> omega
    · unfold ringColor
      rw [hnext]
      split_ifs <;> simp <;> omega

private theorem ring_interval_variation {V E : Type} [Fintype E] [Fintype V]
    {r : ℕ} [NeZero r] (g : E → Ends V × Ends V) (w : TopBundle r E → ℕ)
    {i j : Fin r} (hij : i < j) :
    variation (ring g) w (fun p : Children r V => ringColor i j p.1) =
      w (.inl (false, i)) + w (.inl (true, i)) +
        w (.inl (false, j)) + w (.inl (true, j)) := by
  let X : Children r V → Bool := fun p => ringColor i j p.1
  have hedge (b : Bool) (q : Fin r) :
      X ((ring g (.inl (b, q))).1) ≠ X ((ring g (.inl (b, q))).2) ↔
        q = i ∨ q = j := by
    change X (orient b (q, .inl b) (q + 1, .inl b)).1 ≠
        X (orient b (q, .inl b) (q + 1, .inl b)).2 ↔ q = i ∨ q = j
    unfold orient X
    cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Prod.fst]
    · exact ring_change hij q
    · simpa only [ne_comm] using ring_change hij q
  have hinter (k : Fin r) (e : E) :
      ¬(X ((ring g (.inr (k, e))).1) ≠ X ((ring g (.inr (k, e))).2)) := by
    change ¬(X (k, (g e).1) ≠ X (k, (g e).2))
    simp [X]
  have hsum (b : Bool) :
      (∑ q : Fin r, if q = i ∨ q = j then w (.inl (b, q)) else 0) =
        w (.inl (b, i)) + w (.inl (b, j)) := by
    calc
      _ = ∑ q : Fin r,
          ((if q = i then w (.inl (b, q)) else 0) +
            if q = j then w (.inl (b, q)) else 0) := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases hqi : q = i
        · subst q
          simp [hij.ne]
        · by_cases hqj : q = j
          · subst q
            simp [hqi, hij.ne]
          · simp [hqi, hqj]
      _ = _ := by
        rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']
  change (∑ e : TopBundle r E,
      if X ((ring g e).1) ≠ X ((ring g e).2) then w e else 0) = _
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_prod_type]
  simp_rw [hedge, hinter, hsum]
  simp
  omega

private theorem ring_empty_slots_of_lt {V E : Type} [Fintype E] [Fintype V]
    {r : ℕ} [NeZero r] {g : E → Ends V × Ends V} {w : TopBundle r E → ℕ}
    (h : Spanning (ring g) w) {i j : Fin r} (hij : i < j)
    (hi : w (.inl (false, i)) + w (.inl (true, i)) = 0)
    (hj : w (.inl (false, j)) + w (.inl (true, j)) = 0) : False := by
  let X : Children r V → Bool := fun p => ringColor i j p.1
  have hnonconst : ∃ u v, X u ≠ X v := by
    refine ⟨(i, .inl false), (j, .inl false), ?_⟩
    simp [X, ringColor]
    omega
  have hcut := h.2 X hnonconst
  rw [ring_interval_variation g w hij] at hcut
  omega

/-- Two zero-capacity top slots in a spanning ring are equal. -/
theorem Spanning.ring_empty_slots {V E : Type} [Fintype E] [Fintype V]
    {r : ℕ} [NeZero r] {g : E → Ends V × Ends V} {w : TopBundle r E → ℕ}
    (h : Spanning (ring g) w) (i j : Fin r)
    (hi : w (.inl (false, i)) + w (.inl (true, i)) = 0)
    (hj : w (.inl (false, j)) + w (.inl (true, j)) = 0) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ring_empty_slots_of_lt h hij hi hj
  · exact ring_empty_slots_of_lt h hji hj hi

#print axioms Filled.block_child
#print axioms Spanning.ring_child
#print axioms Filled.rows_empty_slots
#print axioms Filled.block_empty_slots
#print axioms Spanning.ring_empty_slots

end DirectedGap
