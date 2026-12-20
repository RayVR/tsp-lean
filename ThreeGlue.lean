import ThreeParity
import RankIsolate
import MatchingCoupling

/-!
# A joint distribution with equal marks

The joint distribution preserves the weights of each mixture.
-/

namespace RailBridge.Seam
open Finset

/-- Two finite mixtures with equal mark sums have a joint mixture on equal marks. -/
theorem same_mark {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (m : I → K) (n : J → K)
    (hm : ∀ k, (∑ i, if m i = k then p i else 0) = ∑ j, if n j = k then q j else 0) :
    ∃ (W : Type) (_ : Fintype W) (ρ : W → ℝ) (i : W → I) (j : W → J),
      (∀ w, 0 ≤ ρ w) ∧ (∀ w, m (i w) = n (j w)) ∧
      (∀ f : I → ℝ, (∑ w, ρ w * f (i w)) = ∑ a, p a * f a) ∧
      (∀ f : J → ℝ, (∑ w, ρ w * f (j w)) = ∑ b, q b * f b) := by
  classical
  let D : K → K → ℝ := fun a b => if a = b then ∑ i, if m i = a then p i else 0 else 0
  have hD (a b : K) : 0 ≤ D a b := by
    simp only [D]
    split
    · exact sum_nonneg fun i _ => by split <;> [exact hp i; exact le_rfl]
    · exact le_rfl
  have hrow (a : K) : ∑ b, D a b = ∑ i, if m i = a then p i else 0 := by
    simp [D]
  have hcol (b : K) : ∑ a, D a b = ∑ j, if n j = b then q j else 0 := by
    simp [D, hm]
  obtain ⟨w, hw, hwi, hwj, hblock⟩ := OddMatching.coupling p q m n D hp hq hD hrow hcol
  have hzero {a : I} {b : J} (hab : m a ≠ n b) : w a b = 0 := by
    have h0 : (∑ x : I × J, if m x.1 = m a ∧ n x.2 = n b then w x.1 x.2 else 0) = 0 := by
      rw [Fintype.sum_prod_type, hblock]
      simp [D, hab]
    have hnn : ∀ x ∈ (univ : Finset (I × J)),
        0 ≤ if m x.1 = m a ∧ n x.2 = n b then w x.1 x.2 else 0 := fun x _ => by
      split <;> [exact hw x.1 x.2; exact le_rfl]
    simpa using (sum_eq_zero_iff_of_nonneg hnn).mp h0 (a, b) (mem_univ _)
  have hsub (g : I → J → ℝ) (hg : ∀ a b, m a ≠ n b → g a b = 0) :
      (∑ x : {x : I × J // m x.1 = n x.2}, g x.1.1 x.1.2) = ∑ a, ∑ b, g a b := by
    rw [← Fintype.sum_prod_type (f := fun x : I × J => g x.1 x.2),
      ← sum_subtype (univ.filter fun x : I × J => m x.1 = n x.2) (fun _ => by simp)
        (fun x : I × J => g x.1 x.2),
      sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases hx : m x.1 = n x.2
    · simp [hx]
    · simp [hx, hg x.1 x.2 hx]
  refine ⟨{x : I × J // m x.1 = n x.2}, inferInstance, fun x => w x.1.1 x.1.2,
    fun x => x.1.1, fun x => x.1.2, fun x => hw x.1.1 x.1.2, fun x => x.2, ?_, ?_⟩
  · intro f
    rw [hsub (fun a b => w a b * f a) fun a b hab => by simp [hzero hab]]
    exact sum_congr rfl fun a _ => by rw [← sum_mul, hwi a]
  · intro f
    rw [hsub (fun a b => w a b * f b) fun a b hab => by simp [hzero hab], sum_comm]
    exact sum_congr rfl fun b _ => by rw [← sum_mul, hwj b]

#print axioms same_mark
end RailBridge.Seam

/-!
# A rank test for three common vertices

The two odd ports are in the same component.
Only the third port can be in a different component.
-/

namespace RailBridge.Seam
open Finset Paired

variable {L R V E D I : Type} [Fintype L] [Fintype R] [Fintype V]
    [Fintype E] [Fintype D] [Fintype I]
    {a : E → L × L} {b : D → R × R}
    {u : Fin 3 → L} {v : Fin 3 → R}
    {p : I → ℝ} {X : I → E → Bool} {Y : I → D → Bool}

/-- Each exceptional port has a limit of one third.
All exceptions in the two colors together have a limit of two thirds. -/
theorem three_rank (l : L → V) (r : R → V) (hport : ∀ j, l (u j) = r (v j))
    (cover : ∀ w, (∃ s, l s = w) ∨ ∃ t, r t = w)
    (hp : ∀ i, 0 ≤ p i) (ha : PortRank a u p X) (hb : PortRank b v p Y)
    (m : I → Fin 3) (he : ∀ i c, OddPair a u (m i) (color (X i) c))
    (ok : I × Bool → Bool)
    (hl : ∀ i, ok (i,false) = true → Together a u (color (X i) false))
    (hr : ∀ i, ok (i,true) = true → Together b v (color (Y i) true))
    (hone : ∀ j, (∑ i : I × Bool, if ok i = false ∧ m i.1 = j then p i.1 else 0) ≤ 1/3)
    (hall : (∑ i : I × Bool, if ok i then 0 else p i.1) ≤ 2/3) :
    ColorRank (joined l r a b) p (fun i => Sum.elim (X i) (Y i)) := by
  let bad (i : I × Bool) : Option (Fin 3) := if ok i then none else some (m i.1)
  let T (i : I × Bool) := univ.filter fun e : Fin 3 × Fin 3 =>
    bad i ≠ some e.1 ∧ bad i ≠ some e.2
  have hT : RankBound id T (fun i : I × Bool => p i.1) (1/3) := by
    intro α _ h f hc hf
    refine rank_of_one_exception (g := id) (S := T) (p := fun i => p i.1)
      bad (fun i => hp i.1) (by norm_num : (0:ℝ) ≤ 1/3) ?_ ?_ ?_ h f hc hf
    · intro j
      refine le_trans (sum_le_sum fun i _ => ?_) (hone j)
      cases hi : ok i <;> simp [bad, hi]
    · refine le_trans (sum_le_sum fun i _ => ?_) (hall.trans_eq (by norm_num))
      cases hi : ok i <;> simp [bad, hi]
    · intro i z hz x y hx hy
      exact hz (x,y) (mem_filter.mpr ⟨mem_univ _, hx, hy⟩)
  let g := joined l r a b
  let S (i : I × Bool) := color (Sum.elim (X i.1) (Y i.1)) i.2
  have left (i : I × Bool) (z : V → Bool) (hz : ∀ e ∈ S i, z (g e).1 = z (g e).2) :
      ∀ e ∈ color (X i.1) i.2, (z ∘ l) (a e).1 = (z ∘ l) (a e).2 :=
    fun e he => hz (.inl e) (by simpa [S, color] using he)
  have right (i : I × Bool) (z : V → Bool) (hz : ∀ e ∈ S i, z (g e).1 = z (g e).2) :
      ∀ e ∈ color (Y i.1) i.2, (z ∘ r) (b e).1 = (z ∘ r) (b e).2 :=
    fun e he => hz (.inr e) (by simpa [S, color] using he)
  intro α _ h f hc hf
  refine hT.amalgam (g := g) (S := S) (fun j => l (u j)) l r cover
    ⟨u 0, v 0, hport 0⟩ ha hb ?_ ?_ ?_ h f hc hf
  · rintro i z hz ⟨x,y⟩ hxy
    change z (l (u x)) = z (l (u y))
    by_cases hi : ok i = true
    · rcases i with ⟨i,_|_⟩
      · exact hl i hi (z ∘ l) (left _ z hz) x y
      · rw [hport, hport]
        exact hr i hi (z ∘ r) (right _ z hz) x y
    · have hne : m i.1 ≠ x ∧ m i.1 ≠ y := by simpa [T, bad, hi] using hxy
      exact (he i.1 i.2).links (z ∘ l) (left i z hz) x y hne.1.symm hne.2.symm
  · rintro i z hz hm (e|e) he'
    · exact left i z hz e (by simpa using he')
    · exact hm _ _
  · rintro i z hz hm (e|e) he'
    · exact right i z hz e (by simpa using he')
    · simpa only [Function.comp_apply, hport] using hm e.1 e.2

#print axioms three_rank

end RailBridge.Seam

/-!
# A joint color distribution across three common vertices

The pieces need only the same distribution of the third port.
For each color, the test counts a failure if the specified piece does not supply a connection to this port.
-/

namespace RailBridge.Seam
open Finset Paired

variable {L R V E D I J : Type} [Fintype L] [Fintype R] [Fintype V]
    [Fintype E] [Fintype D] [Fintype I] [Fintype J]
    {a : E → L × L} {b : D → R × R} {u : Fin 3 → L} {v : Fin 3 → R}
    {p : I → ℝ} {q : J → ℝ} {X : I → E → Bool} {Y : J → D → Bool}

/-- The failure weights are unconditional. A different side supplies each color. -/
theorem three_glue (l : L → V) (r : R → V) (hport : ∀ j, l (u j) = r (v j))
    (cover : ∀ w, (∃ s, l s = w) ∨ ∃ t, r t = w)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hp1 : ∑ i, p i = 1)
    (ha : PortRank a u p X) (hb : PortRank b v q Y)
    (m : I → Fin 3) (n : J → Fin 3)
    (hm : ∀ k, (∑ i, if m i = k then p i else 0) = ∑ j, if n j = k then q j else 0)
    (hx : ∀ i c, OddPair a u (m i) (color (X i) c))
    (hy : ∀ j c, OddPair b v (n j) (color (Y j) c))
    (s : I → Bool) (t : J → Bool)
    (hl : ∀ i, s i = true → Together a u (color (X i) false))
    (hr : ∀ j, t j = true → Together b v (color (Y j) true))
    (hone : ∀ k, (∑ i, if s i = false ∧ m i = k then p i else 0) +
      (∑ j, if t j = false ∧ n j = k then q j else 0) ≤ 1/3)
    (hall : (∑ i, if s i then 0 else p i) + (∑ j, if t j then 0 else q j) ≤ 2/3) :
    ∃ (W : Type) (_ : Fintype W) (ρ : W → ℝ) (Z : W → E ⊕ D → Bool),
      (∀ w, 0 ≤ ρ w) ∧ (∑ w, ρ w = 1) ∧
      (∀ w c, EvenState (joined l r a b) (color (Z w) c)) ∧
      ColorRank (joined l r a b) ρ Z := by
  classical
  obtain ⟨W, _, ρ, i, j, hρ, hmark, h₁, h₂⟩ := same_mark p q hp hq m n hm
  let ok (w : W × Bool) := if w.2 then t (j w.1) else s (i w.1)
  refine ⟨W, inferInstance, ρ, fun w => Sum.elim (X (i w)) (Y (j w)), hρ, ?_, ?_, ?_⟩
  · simpa [hp1] using h₁ (fun _ => 1)
  · intro w c
    exact join_even l r hport (hx (i w) c) (by rw [hmark]; exact hy (j w) c)
  · intro α _ H f hc hf
    refine three_rank l r hport cover hρ (ha.pull hρ i h₁) (hb.pull hρ j h₂)
      (m ∘ i) (fun w => hx (i w)) ok (fun w => hl (i w)) (fun w => hr (j w))
      ?_ ?_ H f hc hf
    · intro k
      refine le_trans (le_of_eq ?_) (hone k)
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ok, Bool.false_eq_true, ↓reduceIte,
        Function.comp_apply, sum_add_distrib, add_comm]
      have hleft := h₁ (fun a => if s a = false ∧ m a = k then 1 else 0)
      have hright := h₂ (fun a => if t a = false ∧ n a = k then 1 else 0)
      simp only [mul_ite, mul_zero, mul_one] at hleft hright
      rw [hleft]
      simp only [hmark, hright]
    · refine le_trans (le_of_eq ?_) hall
      rw [Fintype.sum_prod_type]
      have hleft := h₁ (fun a => if s a then 0 else 1)
      have hright := h₂ (fun a => if t a then 0 else 1)
      simp only [mul_ite, mul_zero, mul_one] at hleft hright
      simp only [Fintype.sum_bool, ok, Bool.false_eq_true, ↓reduceIte, sum_add_distrib,
        hleft, hright, add_comm]

#print axioms three_glue

end RailBridge.Seam
