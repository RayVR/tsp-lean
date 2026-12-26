import GridLift
import TurnPorts

/-!
# Distance coordinates and names at each site

Reserve one coordinate for each local name. A longer scale
on the other coordinates keeps the maximum away from the
reserved coordinates on each support edge. The first coordinate
changes at each step between sites.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum
noncomputable section

variable {V : Type} {k n D B : ℕ}

/-- Give each base vertex and each local name a separate coordinate.
Coordinate zero records a base vertex. -/
theorem distance_axes [Fintype V] (r : V)
    (h : Fintype.card V + Fintype.card (PortName k) < D) :
    ∃ (label : Fin D → V) (tag : Fin D → Option (PortName k)),
      (∀ v, ∃ a, label a = v ∧ tag a = none) ∧ (∀ t, ∃ a, tag a = some t) ∧
      (∀ j : Fin D, j.val = 0 → tag j = none) := by
  cases D with
  | zero => omega
  | succ D =>
    have hc : Fintype.card (V ⊕ PortName k) ≤ Fintype.card (Fin D) := by
      rw [Fintype.card_sum,Fintype.card_fin]
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    haveI : Nonempty (V ⊕ PortName k) := ⟨.inl r⟩
    let b : Fin (D+1) → V ⊕ PortName k := Fin.cases (.inl r) (Function.invFun e)
    have hb (v : V ⊕ PortName k) : b (e v).succ = v := by
      simpa [b] using Function.leftInverse_invFun e.injective v
    refine ⟨fun j => Sum.elim id (fun _ => r) (b j),
      fun j => Sum.elim (fun _ => none) some (b j),?_,?_,?_⟩
    · exact fun v => ⟨(e (.inl v)).succ,by simp [hb]⟩
    · exact fun t => ⟨(e (.inr t)).succ,by simp [hb]⟩
    intro j hj
    have hz : j = 0 := Fin.ext hj
    subst j
    rfl

/-- The reserved axes have the usual site scale. The other axes use four times this scale. -/
def stretch (tag : Fin D → Option (PortName k)) (u : V → Fin D → ℕ) (p : V) (a : Fin D) : ℕ :=
  if tag a = none then 4 * u p a else u p a

variable {tag : Fin D → Option (PortName k)} {u : V → Fin D → ℕ}

theorem stretch_bounds (tag : Fin D → Option (PortName k)) (u : V → Fin D → ℕ) (p q) :
    boxDist u p q ≤ boxDist (stretch tag u) p q ∧
      boxDist (stretch tag u) p q ≤ 4 * boxDist u p q := by
  constructor
  · apply Finset.sup_le
    intro a _
    apply le_trans _ (box_coord _ p q a)
    unfold stretch
    split
    · rw [Nat.dist_mul_left]
      omega
    exact le_rfl
  apply Finset.sup_le
  intro a _
  have h := box_coord u p q a
  unfold stretch
  split
  · rw [Nat.dist_mul_left]; omega
  omega

variable {f : V → V → ℕ} {label : Fin D → V}

/-- The coordinate for the second city attains the maximum within one site. -/
theorem stretch_same (ht : ∀ v, ∃ a, label a = v ∧ tag a = none)
    (hd : ∀ i, f i i = 0) (hs : ∀ i j, f i j = f j i)
    (htri : ∀ i j l, f i l ≤ f i j + f j l)
    (i : Fin D → Fin n) (v w : V) :
    boxDist (stretch tag (site B label f)) (i,v) (i,w) = 4 * f v w := by
  apply le_antisymm
  · have h := (stretch_bounds tag (site B label f) (i,v) (i,w)).2
    have hl : Function.Surjective label := fun v => (ht v).imp fun _ h => h.1
    rwa [site_same B hl hd hs htri] at h
  obtain ⟨a,ha,hb⟩ := ht w
  apply le_trans _ (box_coord _ _ _ a)
  simp only [stretch,hb,if_true,Nat.dist_mul_left,site,ha,hd,Nat.dist_add_add_left,
    Nat.dist_zero_right,le_refl]

private theorem stretch_jump (hb : ∀ i j, f i j ≤ B)
    (label : Fin D → V) {i j : Fin D → Fin n} {a : Fin D}
    (ha : tag a = none) (hne : i a ≠ j a) (v w : V) :
    32 * B ≤ boxDist (stretch tag (site (4*B) label f)) (i,v) (j,w) := by
  apply le_trans _ (box_coord _ _ _ a)
  have h : 3*(4*B) ≤ Nat.dist (3*(4*B)*(i a).val) (3*(4*B)*(j a).val) := by
    rw [Nat.dist_mul_left]
    exact Nat.le_mul_of_pos_right _ (Nat.dist_pos_of_ne (fun he => hne (Fin.ext he)))
  have := hb v (label a)
  have := hb w (label a)
  simp only [stretch,ha,if_true,Nat.dist_mul_left,site]
  unfold Nat.dist at *
  omega

variable [DecidableEq V] {σ : Equiv.Perm (Fin D → Fin n)} {S : Finset V}
    {r : V} {x : V → V → ℝ}

/-- The displacement of the first coordinate keeps every external
edge away from its maximum on all the reserved axes. -/
theorem stretch_gap (hD : 0 < D) (hB : 0 < B)
    (ht : ∀ v, ∃ a, label a = v ∧ tag a = none)
    (h₀ : ∀ j : Fin D, j.val = 0 → tag j = none)
    (hd : ∀ i, f i i = 0) (hs : ∀ i j, f i j = f j i)
    (hp : ∀ i j, i ≠ j → 0 < f i j)
    (htri : ∀ i j l, f i l ≤ f i j + f j l)
    (hb : ∀ i j, f i j ≤ B) (hx : ∀ i, x i i = 0)
    (hσ : ∀ i j, Nat.dist (i j).val (σ i j).val ≤ 2)
    (hm : ∀ j : Fin D, j.val = 0 → ∀ i, i j ≠ σ i j)
    (p q) (he : 0 < point σ r S x p q) (a : Fin D) (ha : tag a ≠ none) :
    let u := stretch tag (site (4*B) label f)
    Nat.dist (u p a) (u q a) < boxDist u p q := by
  obtain ⟨i,v⟩ := p
  obtain ⟨j,w⟩ := q
  have hl : Function.Surjective label := fun v => (ht v).imp fun _ h => h.1
  have hh : ∀ i j, f i j ≤ 4 * B := fun i j => by have := hb i j; omega
  have hle := box_coord (site (4*B) label f) (i,v) (j,w) a
  dsimp only
  rw [stretch,stretch,if_neg ha,if_neg ha]
  by_cases hij : i = j
  · subst j
    rw [stretch_same ht hd hs htri]
    rw [site_same _ hl hd hs htri] at hle
    have hv : v ≠ w := by
      rintro rfl
      simp [point,hx] at he
    have := hp v w hv
    omega
  have hstep := support_step (label := label) hh hσ _ _ he
  let b : Fin D := ⟨0,hD⟩
  have hne : i b ≠ j b := by
    unfold point at he
    simp only at he
    split at he
    · rename_i heq
      unfold shift at heq
      split_ifs at heq
      · exact (hij (σ.symm.injective heq)).elim
      · have hji : σ j = i := σ.eq_symm_apply.mp heq.symm
        exact hji ▸ Ne.symm (hm b rfl j)
      · have hij' : σ i = j := σ.eq_symm_apply.mp heq
        exact hij' ▸ hm b rfl i
      exact (hij heq).elim
    exact (lt_irrefl 0 he).elim
  have := stretch_jump hb label (h₀ b rfl) hne v w
  omega

omit [DecidableEq V] in
/-- Each pair pays at least four times its sum of projection prices. -/
theorem stretch_price (ht : ∀ v, ∃ a, label a = v ∧ tag a = none)
    (hd : ∀ i, f i i = 0) (hs : ∀ i j, f i j = f j i)
    (htri : ∀ i j l, f i l ≤ f i j + f j l)
    (hb : ∀ i j, f i j ≤ B) (r : V) (p q : (Fin D → Fin n) × V) :
    4 * price r (fun i j => (f i j : ℝ)) p q ≤
      (boxDist (stretch tag (site (4*B) label f)) p q : ℝ) := by
  obtain ⟨i,v⟩ := p
  obtain ⟨j,w⟩ := q
  rw [price_eq (fun i => by simp [hd])]
  simp only
  split
  · subst j
    rw [stretch_same ht hd hs htri,Nat.cast_mul,Nat.cast_ofNat]
  rename_i h
  have hlo := (site_different label (fun i j => show f i j ≤ 4*B by have := hb i j; omega)
    h v w).trans (stretch_bounds tag _ _ _).1
  exact_mod_cast (show 4 * (f v r + f r w) ≤
      boxDist (stretch tag (site (4*B) label f)) (i,v) (j,w) by
    have := hb v r
    have := hb r w
    omega)

#print axioms distance_axes
#print axioms stretch_gap
#print axioms stretch_price

end
end RailBridge.Layers
