import ActivePorts
import MatchedClasses

/-!
# A split of the four ports

When one color uses all four ports, its restriction to a shore can put two pairs in different components.
-/

namespace RailBridge.Seam
open Finset Paired TwoPort CutParityLaw

variable {L E : Type}

/-- A shore can have this split in the color that uses all four ports. -/
def Breaks (a : E → L × L) (u : Port → L) (x : E ⊕ Port → Bool) (k : Fin 3) : Prop :=
  ∃ (c : Bool) (z : L → Bool), (∀ i, x (.inr i) = c) ∧
    (∀ e, x (.inl e) = c → z (a e).1 = z (a e).2) ∧
    ∀ i, z (u i) = z (u (false,false)) ↔ i = (false,false) ∨ i = mate k

end RailBridge.Seam

/-!
# Maximum of one split of the four ports

A label that is constant on internal edges of one color has sum zero on the four ports.
Thus a shore has a maximum of one split of the four ports.
-/

namespace RailBridge.Seam
open Finset Paired TwoPort CutParityLaw

variable {L E : Type} [Fintype E] {a : E → L × L} {u : Port → L} {x : E ⊕ Port → Bool}

/-- A label that is constant on internal edges of color `c` has sum zero on the four ports. -/
theorem port_sum (hc : ∀ c, EvenState (close a u) (color x c))
    (c : Bool) (hm : ∀ i, x (.inr i) = c) (z : L → Bool)
    (hz : ∀ e, x (.inl e) = c → z (a e).1 = z (a e).2) :
    (∑ i : Port, ((z (u i)).toNat : ZMod 2)) = 0 := by
  let f : Option L → ZMod 2 := Option.elim' 0 fun v => ((z v).toNat : ZMod 2)
  have h := hc c f
  rw [color, sum_filter, Fintype.sum_sum_type] at h
  have hL : (∑ e : E, if x (.inl e) = c then f (close a u (.inl e)).1 + f (close a u (.inl e)).2
      else 0) = 0 := by
    refine sum_eq_zero fun e _ => ?_
    split_ifs with he
    · simp only [close, f, Option.elim'_some, hz e he, CharTwo.add_self_eq_zero]
    · rfl
  rw [hL, zero_add] at h
  simpa only [hm, ↓reduceIte, close, f, Option.elim'_some, Option.elim'_none, add_zero] using h

private theorem pair_conj_sum_ne : ∀ i j : Fin 3, i ≠ j →
    (∑ p : Port, (((decide (p = (false, false) ∨ p = mate i) &&
      decide (p = (false, false) ∨ p = mate j)).toNat : ZMod 2))) ≠ 0 := by
  decide

/-- A shore has a maximum of one split of the four ports. -/
theorem breaks_unique (hc : ∀ c, EvenState (close a u) (color x c)) :
    ∀ i j, Breaks a u x i → Breaks a u x j → i = j := by
  rintro i j ⟨c₁, z, hm₁, hz, hpi⟩ ⟨c₂, w, hm₂, hw, hpj⟩
  have hceq : c₂ = c₁ := (hm₂ (false, false)).symm.trans (hm₁ (false, false))
  subst c₂
  by_contra hne
  let q : L → Bool := fun v =>
    decide (z v = z (u (false, false))) && decide (w v = w (u (false, false)))
  have hsum : (∑ p : Port, ((q (u p)).toNat : ZMod 2)) = 0 :=
    port_sum hc c₁ hm₁ q fun e he => by simp [q, hz e he, hw e he]
  have hqp (p : Port) : q (u p) = (decide (p = (false, false) ∨ p = mate i) &&
      decide (p = (false, false) ∨ p = mate j)) := by
    simp [q, hpi, hpj]
  simp_rw [hqp] at hsum
  exact pair_conj_sum_ne i j hne hsum

#print axioms port_sum
#print axioms breaks_unique

end RailBridge.Seam

/-!
# Active ports obey `Linked` when the two shores do not have the same split

A label with sum zero on the four ports is constant or gives one of the three splits.
If the two shores do not have the same split, the four active ports obey `Linked`.
-/

namespace RailBridge.Seam
open Finset Paired TwoPort CutParityLaw

variable {L R E F : Type} [Fintype E] [Fintype F]
    {a : E → L × L} {b : F → R × R} {u : Port → L} {v : Port → R}
    {x : E ⊕ Port → Bool} {y : F ⊕ Port → Bool}

private theorem even_nonconst_split :
    ∀ f : Port → Bool, (∑ p : Port, ((f p).toNat : ZMod 2)) = 0 →
      (∃ i j, f i ≠ f j) →
      ∃! k : Fin 3, ∀ p : Port, f p = f (false, false) ↔ p = (false, false) ∨ p = mate k := by
  dsimp only [ExistsUnique]
  decide

/-- If one color uses all four ports and the two shores do not have the same split,
the active ports obey `Linked`. -/
theorem linked_of_compatible (hx : ∀ c, EvenState (close a u) (color x c))
    (he : x ∘ Sum.inr = y ∘ Sum.inr)
    (hc : ∀ k, Breaks a u x k → ¬ Breaks b v y k)
    (c : Bool) (h4 : 4 ≤ (color (x ∘ Sum.inr) c).card) :
    Linked a u b v (color (x ∘ Sum.inl) c) (color (y ∘ Sum.inl) c) (color (x ∘ Sum.inr) c) := by
  have hK : color (x ∘ Sum.inr) c = univ :=
    eq_univ_of_card _ (le_antisymm (card_le_univ _) h4)
  have hmx (p : Port) : x (.inr p) = c := by
    have hp : p ∈ color (x ∘ Sum.inr) c := hK ▸ mem_univ p
    simpa [color] using hp
  have hmy (p : Port) : y (.inr p) = c := (congrFun he p).symm.trans (hmx p)
  intro z w hz hw hzw i _ j _
  by_contra hne
  have hz' (e : E) (he : x (.inl e) = c) : z (a e).1 = z (a e).2 :=
    hz e (by simpa [color] using he)
  have hw' (e : F) (he : y (.inl e) = c) : w (b e).1 = w (b e).2 :=
    hw e (by simpa [color] using he)
  have hsum : (∑ p : Port, ((z (u p)).toNat : ZMod 2)) = 0 :=
    port_sum hx c hmx z hz'
  obtain ⟨k, hk, _⟩ := even_nonconst_split (z ∘ u) hsum ⟨i, j, hne⟩
  have hzw' (p : Port) : z (u p) = w (v p) := hzw p (hK ▸ mem_univ p)
  exact hc k ⟨c, z, hmx, hz', hk⟩
    ⟨c, w, hmy, hw', fun p => by simpa [hzw' p, hzw' (false, false)] using hk p⟩

#print axioms linked_of_compatible

end RailBridge.Seam

/-!
# Matched boundary colors on a cut of four edges

One color has no active port when the other color uses all four ports.
Each shore has at most one separation of the four ports in that color.
-/

namespace RailBridge.Seam
open Finset Paired TwoPort CutParityLaw
open scoped Classical

variable {L R E F I J : Type} [Fintype L] [Fintype R] [Fintype E] [Fintype F]
    [Fintype I] [Fintype J]
    {a : E → L × L} {b : F → R × R} {u : Port → L} {v : Port → R}
    {X : I → E ⊕ Port → Bool} {Y : J → F ⊕ Port → Bool} {p : I → ℝ} {q : J → ℝ}

private lemma empty_mass (x : Port → Bool) (d : ℝ) :
    (∑ c, if color x c = ∅ then d else 0) =
      if ∀ k, x k = x (false,false) then d else 0 := by
  have key : ∀ y : Port → Bool,
      (color y true = ∅ ↔ (∀ k, y k = y (false,false)) ∧ y (false,false) = false) ∧
      (color y false = ∅ ↔ (∀ k, y k = y (false,false)) ∧ y (false,false) = true) := by decide
  rw [Fintype.sum_bool]
  simp only [(key x).1, (key x).2]
  cases h : x (false,false) <;> simp

omit [Fintype E] in
private lemma absence {W : Type} [Fintype W] {ρ : W → ℝ} {i : W → I}
    (h : ∀ c : I → ℝ, (∑ w, ρ w * c (i w)) = ∑ a, p a * c a) :
    (∑ w : W × Bool, if color (X (i w.1) ∘ Sum.inr) w.2 = ∅ then ρ w.1 else 0) =
      ∑ k, if ∀ t, X k (.inr t) = X k (.inr (false,false)) then p k else 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [empty_mass, Function.comp_apply]
  simpa only [mul_ite, mul_one, mul_zero] using
    h (fun k => if ∀ t, X k (.inr t) = X k (.inr (false,false)) then 1 else 0)

/-- The cut edges have the same colors and the two shores have no common split.
The distribution on each complete piece stays the same. -/
theorem four_glue [Nonempty L]
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hp1 : ∑ i, p i = 1)
    (ha : ColorRank (close a u) p X) (hb : ColorRank (close b v) q Y)
    (hx : ∀ i c, EvenState (close a u) (color (X i) c))
    (hy : ∀ j c, EvenState (close b v) (color (Y j) c))
    (hm : ∀ m : Port → Bool, (∑ i, if X i ∘ Sum.inr = m then p i else 0) =
      ∑ j, if Y j ∘ Sum.inr = m then q j else 0)
    (hmono : 1/3 ≤ ∑ i, if ∀ k, X i (.inr k) = X i (.inr (false,false)) then p i else 0)
    (hs : ∀ (m : Port → Bool) k,
      (∑ i, if X i ∘ Sum.inr = m ∧ Breaks a u (X i) k then p i else 0) +
      (∑ j, if Y j ∘ Sum.inr = m ∧ Breaks b v (Y j) k then q j else 0) ≤
      ∑ i, if X i ∘ Sum.inr = m then p i else 0) :
    ∃ (W : Type) (_ : Fintype W) (ρ : W → ℝ) (i : W → I) (j : W → J),
      (∀ w, 0 ≤ ρ w) ∧ (∑ w, ρ w = 1) ∧
      (∀ f : I → ℝ, (∑ w, ρ w * f (i w)) = ∑ t, p t * f t) ∧
      (∀ f : J → ℝ, (∑ w, ρ w * f (j w)) = ∑ t, q t * f t) ∧
      (∀ w, X (i w) ∘ Sum.inr = Y (j w) ∘ Sum.inr) ∧
      (∀ w c, EvenState (junction a u b v) (color (Sum.elim (X (i w) ∘ Sum.inl) (Y (j w))) c)) ∧
      ColorRank (junction a u b v) ρ (fun w => Sum.elim (X (i w) ∘ Sum.inl) (Y (j w))) := by
  obtain ⟨W, _, ρ, i, j, hρ, hmatch, hi, hj⟩ :=
    Join.matched_samples p q hp hq (fun i => X i ∘ Sum.inr) (fun j => Y j ∘ Sum.inr) hm
      (fun i => Breaks a u (X i)) (fun j => Breaks b v (Y j))
      (fun i => breaks_unique (hx i)) (fun j => breaks_unique (hy j)) hs
  refine ⟨W, inferInstance, ρ, i, j, hρ, ?_, hi, hj, fun w => (hmatch w).1, ?_⟩
  · simpa [hp1] using hi (fun _ => 1)
  let A := fun w => X (i w) ∘ Sum.inl
  let B := fun w => Y (j w) ∘ Sum.inl
  let M := fun w => X (i w) ∘ Sum.inr
  have ha' : (fun w => Sum.elim (A w) (M w)) = X ∘ i := by
    funext w e
    cases e <;> rfl
  have hb' : (fun w => Sum.elim (B w) (M w)) = Y ∘ j := by
    funext w e
    cases e with
    | inl e => rfl
    | inr k => exact congrFun (hmatch w).1 k
  have hiso := hmono.trans_eq (absence (X := X) hi).symm
  have full := close_rank (a := a) (u := u) (b := b) (v := v) (p := ρ) A B M
    (by rw [ha']; unfold ColorRank at ha; exact ha.samples hρ i hi)
    (by rw [hb']; unfold ColorRank at hb; exact hb.samples hρ j hj)
    (fun w c => by rw [congrFun ha' w]; exact hx (i w) c)
    (fun w c => by rw [congrFun hb' w]; exact hy (j w) c) hiso
    (fun w c h => linked_of_compatible (hx (i w)) (hmatch w).1 (hmatch w).2 c h)
  have eq (w) : Sum.elim (B w) (M w) = Y (j w) := congrFun hb' w
  simp only [eq] at full
  exact full

#print axioms four_glue

end RailBridge.Seam
