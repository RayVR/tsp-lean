import ChordWalk

/-!
# Substitution for a unit edge

Delete the unit edge and add two unit edges to the new vertices.
The second table contains only the internal edges of the new vertices.
-/

namespace ChordLift

open Finset FractionalCuts RailBridge.Subdivision

variable {V W R : Type} [DecidableEq V] [DecidableEq W]

/-- Replace the edge `uv` with two links and an internal table. -/
def insertPair (u v : V) (a b : W) [Zero R] (x : V → V → R) (y : W → W → R) :
    V ⊕ W → V ⊕ W → R
  | .inl i, .inl j => if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then 0 else x i j
  | .inl i, .inr j => if (i = u ∧ j = a) ∨ (i = v ∧ j = b) then x u v else 0
  | .inr j, .inl i => if (i = u ∧ j = a) ∨ (i = v ∧ j = b) then x u v else 0
  | .inr i, .inr j => y i j

variable {u v : V} {a b : W}

theorem insertPair_symm [Zero R] {x : V → V → R} {y : W → W → R}
    (hx : ∀ i j, x i j = x j i) (hy : ∀ i j, y i j = y j i) (p q : V ⊕ W) :
    insertPair u v a b x y p q = insertPair u v a b x y q p := by
  cases p <;> cases q <;> simp only [insertPair]
  · rw [hx]; simp only [and_comm, or_comm]
  exact hy _ _

end ChordLift

namespace ChordLift

open Finset FractionalCuts RailBridge.Subdivision

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {u v : V} {a b : W}

theorem insertPair_old_degree {R : Type} [AddCommMonoid R]
    (x : V → V → R) (y : W → W → R) (hx : ∀ i j, x i j = x j i)
    (huv : u ≠ v) (a b : W) (p : V) :
    (∑ q, insertPair u v a b x y (.inl p) q) = ∑ q, x p q := by
  rw [Fintype.sum_sum_type]
  by_cases h : p = u
  · subst p
    have ha : ∀ q, (if q = v then 0 else x u q) + (if q = v then x u v else 0) = x u q := by
      intro q
      by_cases hq : q = v <;> simp [hq]
    simpa [insertPair,huv,sum_add_distrib] using
      (sum_congr (s₁ := univ) rfl fun i _ => ha i)
  by_cases h' : p = v
  · subst p
    have ha : ∀ q, (if q = u then 0 else x v q) + (if q = u then x u v else 0) = x v q := by
      intro q
      by_cases hq : q = u <;> simp [hq,hx u v]
    simpa [insertPair,h,sum_add_distrib] using
      (sum_congr (s₁ := univ) rfl fun i _ => ha i)
  simp [insertPair,h,h']

theorem insertPair_new_degree {R : Type} [AddCommMonoid R]
    (x : V → V → R) (y : W → W → R) (u v : V) (hab : a ≠ b) (p : W) :
    (∑ q, insertPair u v a b x y (.inr p) q) =
      (∑ q, y p q) + (if p = a ∨ p = b then x u v else 0) := by
  rw [Fintype.sum_sum_type]
  by_cases h : p = a
  · subst p; simp [insertPair,hab,add_comm]
  by_cases h' : p = b
  · subst p; simp [insertPair,h,add_comm]
  simp [insertPair,h,h']

variable {k : ℕ} {x : V → V → ℝ} {f : Fin (3*k) → V → V → ℕ}

/-- The new internal edges must connect all new vertices before the two links are added. -/
theorem Cover.pair_cut (hf : Cover x k f) (hx : SubtourFeasible x)
    (huv : u ≠ v) (hu : x u v = 1) (hab : a ≠ b) (j : Fin (3*k)) (y : W → W → ℕ)
    (hs : ∀ i l, y i l = y l i) (hz : ∀ i, y i i = 0)
    (hc : ∀ g : W → Bool, (∀ i l, 0 < y i l → g i = g l) → ∀ i l, g i = g l)
    (hp : ∀ i, Even ((∑ l, y i l) + (if i = a ∨ i = b then f j u v else 0)))
    (g : V ⊕ W → Bool) (hg : PathSubtour.Nonconstant g) :
    2 ≤ railCut (insertPair u v a b (f j) y) g ∧
      Even (railCut (insertPair u v a b (f j) y) g) := by
  apply SquareAxes.cut_count _ (insertPair_symm (hf.symm j) hs) _ _ g
  · by_contra! he
    have hconst : ∀ i l, g (.inr i) = g (.inr l) :=
      hc (fun i => g (.inr i)) (fun i l h => he _ _ h)
    have hu' : g (.inl u) = g (.inr a) := he _ _ (by simpa [insertPair] using hf.unit j u v hu)
    have hv' : g (.inl v) = g (.inr b) := he _ _ (by simpa [insertPair] using hf.unit j u v hu)
    have huv' := hu'.trans ((hconst a b).trans hv'.symm)
    have hold (p q : V) (hpq : 0 < f j p q) : g (.inl p) = g (.inl q) := by
      by_cases h : (p = u ∧ q = v) ∨ (p = v ∧ q = u)
      · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact huv'
        · exact huv'.symm
      exact he _ _ (by simpa only [insertPair,if_neg h] using hpq)
    have hall (p : V ⊕ W) : g p = g (.inr a) := by
      cases p with
      | inl i => exact (hf.constant j (fun l => g (.inl l)) hold i u).trans hu'
      | inr i => exact hconst i a
    obtain ⟨p,q,hpq⟩ := hg
    exact hpq ((hall p).trans (hall q).symm)
  · rintro (p|p) <;> simp [insertPair,hf.diag hx,hz]
  · rintro (p|p)
    · rw [insertPair_old_degree _ _ (hf.symm j) huv]
      exact hf.degree_even hx huv j p
    rw [insertPair_new_degree _ _ _ _ hab]
    exact hp p

#print axioms Cover.pair_cut

end ChordLift
