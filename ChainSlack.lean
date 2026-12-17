import ChainTensor
import ChainJoint
import ChainProduct
import SubtourSquares

/-!
The chain cut slack splits into two local slacks and a terminal term.
-/

namespace TerminalChains

open Finset Localizing

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The directed cut slack on one side of a chain product. -/
def sideSlack (τ : V → V) (f : V → Bool) (r : ℝ)
    (m : Finset (V × V) → ℝ) (S : Finset (V × V)) : ℝ :=
  (((univ.filter (fun u ↦ f u ≠ f (τ u))).card : ℝ) - r) * m S +
    ∑ u, ∑ v ∈ univ.filter (fun v ↦ f u ≠ f v), m (insert (u, v) S)

omit [Fintype V] in
private theorem chainMoment_insert_decomp
    (τ : V → V) (m : Finset (V × V) → ℝ)
    (hτzero : ∀ T u, m (insert (u, τ u) T) = 0)
    (S : Finset ((Bool × V) × (Bool × V))) (hall : allowed τ S)
    (u v : Bool × V) :
    chainMoment τ m (insert (u, v) S) =
      (if link τ u = v then chainMoment τ m S else 0) +
      (if u.1 = v.1 then
        if u.1 then
          m (localSet τ S false) * m (insert (u.2, v.2) (localSet τ S true))
        else
          m (insert (u.2, v.2) (localSet τ S false)) * m (localSet τ S true)
      else 0) := by
  by_cases hlink : link τ u = v
  · subst v
    rw [chainMoment_insert_link]
    rcases u with ⟨z, u⟩
    by_cases hfix : τ u = u
    · cases z <;> simp [link, hfix]
    · cases z <;> simp [link, hfix, hτzero]
  · by_cases hsame : u.1 = v.1
    · rw [chainMoment_insert_same S hall hlink hsame]
      simp [hlink, hsame]
    · rw [chainMoment_insert_forbidden S hlink hsame]
      simp [hlink, hsame]

private theorem cut_sum_decomp
    (τ : V → V) (m : Finset (V × V) → ℝ)
    (hτzero : ∀ T u, m (insert (u, τ u) T) = 0)
    (f : Bool × V → Bool)
    (S : Finset ((Bool × V) × (Bool × V))) (hall : allowed τ S) :
    ∑ u, ∑ v ∈ univ.filter (fun v ↦ f u ≠ f v),
        chainMoment τ m (insert (u, v) S) =
      chainMoment τ m S *
        (((univ.filter (fun v ↦ f (false, v) ≠ f (false, τ v))).card : ℝ) +
         ((univ.filter (fun v ↦ f (true, v) ≠ f (true, τ v))).card : ℝ) +
         2 * (((tips τ univ).filter
           (fun v ↦ f (false, v) ≠ f (true, v))).card : ℝ)) +
      m (localSet τ S true) *
        (∑ u, ∑ v ∈ univ.filter (fun v ↦ f (false, u) ≠ f (false, v)),
          m (insert (u, v) (localSet τ S false))) +
      m (localSet τ S false) *
        (∑ u, ∑ v ∈ univ.filter (fun v ↦ f (true, u) ≠ f (true, v)),
          m (insert (u, v) (localSet τ S true))) := by
  let X : Bool → V → V → ℝ := fun z u v ↦
    if z then
      m (localSet τ S false) * m (insert (u, v) (localSet τ S true))
    else
      m (insert (u, v) (localSet τ S false)) * m (localSet τ S true)
  have hins (u v : Bool × V) := chainMoment_insert_decomp τ m hτzero S hall u v
  have hcombined := combined_cut_sum_eq τ X f
  have hlinks := combined_cut_sum_eq τ (fun _ _ _ ↦ 0) f
  simp only [combined, sum_add_distrib] at hcombined hlinks
  have hlinkeq :
      (∑ u, ∑ v ∈ univ.filter (fun v ↦ f u ≠ f v),
        if link τ u = v then (1 : ℝ) else 0) =
        ((univ.filter (fun v ↦ f (false, v) ≠ f (false, τ v))).card : ℝ) +
        ((univ.filter (fun v ↦ f (true, v) ≠ f (true, τ v))).card : ℝ) +
        2 * (((tips τ univ).filter
          (fun v ↦ f (false, v) ≠ f (true, v))).card : ℝ) := by
    simpa using hlinks
  have hweight :
      (∑ u, ∑ v ∈ univ.filter (fun v ↦ f u ≠ f v),
        if u.1 = v.1 then X u.1 u.2 v.2 else 0) =
        (∑ u, ∑ v ∈ univ.filter (fun v ↦ f (false, u) ≠ f (false, v)),
          X false u v) +
        (∑ u, ∑ v ∈ univ.filter (fun v ↦ f (true, u) ≠ f (true, v)),
          X true u v) := by
    rw [hlinkeq] at hcombined
    linarith
  simp only [hins, sum_add_distrib]
  rw [hweight]
  have hscaled :
      (∑ u, ∑ v ∈ univ.filter (fun v ↦ f u ≠ f v),
        if link τ u = v then chainMoment τ m S else 0) =
        chainMoment τ m S *
          (((univ.filter (fun v ↦ f (false, v) ≠ f (false, τ v))).card : ℝ) +
           ((univ.filter (fun v ↦ f (true, v) ≠ f (true, τ v))).card : ℝ) +
           2 * (((tips τ univ).filter
             (fun v ↦ f (false, v) ≠ f (true, v))).card : ℝ)) := by
    rw [← hlinkeq]
    simp only [mul_sum]
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  rw [hscaled]
  simp only [X, Bool.false_eq_true, if_false, if_true]
  have hfalse :
      (∑ u, ∑ v ∈ univ.filter (fun v ↦ f (false, u) ≠ f (false, v)),
        m (insert (u, v) (localSet τ S false)) * m (localSet τ S true)) =
        m (localSet τ S true) *
          ∑ u, ∑ v ∈ univ.filter (fun v ↦ f (false, u) ≠ f (false, v)),
            m (insert (u, v) (localSet τ S false)) := by
    simp only [mul_sum]
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by ring
  have htrue :
      (∑ u, ∑ v ∈ univ.filter (fun v ↦ f (true, u) ≠ f (true, v)),
        m (localSet τ S false) * m (insert (u, v) (localSet τ S true))) =
        m (localSet τ S false) *
          ∑ u, ∑ v ∈ univ.filter (fun v ↦ f (true, u) ≠ f (true, v)),
            m (insert (u, v) (localSet τ S true)) := by
    simp only [mul_sum]
  rw [hfalse, htrue]
  ring

/-- The chain subtour slack is the sum of two side slacks and a terminal term. -/
theorem subtourResidual_chainMoment_eq
    (τ : V → V) (m : Finset (V × V) → ℝ)
    (hτzero : ∀ T u, m (insert (u, τ u) T) = 0)
    (f : Bool × V → Bool) (r : Bool → ℝ)
    (S : Finset ((Bool × V) × (Bool × V))) :
    SubtourSquares.subtourResidual (chainMoment τ m) f S =
      (1 / 2 : ℝ) *
        (joint τ false (sideSlack τ (fun u ↦ f (false, u)) (r false) m) m S +
         joint τ true (sideSlack τ (fun u ↦ f (true, u)) (r true) m) m S +
         (r false + r true +
            2 * (((tips τ univ).filter
              (fun v ↦ f (false, v) ≠ f (true, v))).card : ℝ) - 4) *
           chainMoment τ m S) := by
  classical
  by_cases hall : allowed τ S
  · rw [SubtourSquares.subtourResidual, linearResidual]
    rw [← Finset.mul_sum]
    have hcut :
        (∑ e ∈ SubtourSquares.cutEdges f, chainMoment τ m (insert e S)) =
          ∑ u, ∑ v ∈ univ.filter (fun v ↦ f u ≠ f v),
            chainMoment τ m (insert (u, v) S) := by
      simpa only [Prod.eta] using
        (SubtourSquares.sum_cutEdges f
          (fun u v ↦ chainMoment τ m (insert (u, v) S)))
    rw [hcut]
    rw [cut_sum_decomp τ m hτzero f S hall]
    simp only [joint, if_pos hall, sideSlack, chainMoment, Bool.not_false,
      Bool.not_true]
    ring
  · have hsup : ∀ u v, ¬ allowed τ (insert (u, v) S) := by
      intro u v h
      exact hall fun e he ↦ h e (mem_insert_of_mem he)
    simp [SubtourSquares.subtourResidual, linearResidual, SubtourSquares.cutEdges,
      chainMoment, joint, hall, hsup]

private theorem psd_add {E : Type} [DecidableEq E] {d : ℕ}
    {a b : Finset E → ℝ} (ha : PSD d a) (hb : PSD d b) :
    PSD d (fun S ↦ a S + b S) := by
  intro T _ S y hS
  have h1 := ha T S y hS
  have h2 := hb T S y hS
  simp only [mul_add, sum_add_distrib]
  linarith

private theorem psd_mul_nonneg {E : Type} [DecidableEq E] {d : ℕ}
    {a : Finset E → ℝ} (ha : PSD d a) {c : ℝ} (hc : 0 ≤ c) :
    PSD d (fun S ↦ c * a S) := by
  intro T _ S y hS
  have h := ha T S y hS
  have heq :
      (∑ i : T, ∑ j : T, y i * y j * (c * a (S i ∪ S j))) =
        c * ∑ i : T, ∑ j : T, y i * y j * a (S i ∪ S j) := by
    simp only [mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact mul_nonneg hc h

/-- Side-slack positivity implies positivity of the chain subtour slack. -/
theorem subtourResidual_chainMoment_psd {d : ℕ}
    (τ : V → V) (m : Finset (V × V) → ℝ)
    (hτzero : ∀ T u, m (insert (u, τ u) T) = 0)
    (hm : PSD d m) (f : Bool × V → Bool) (r : Bool → ℝ)
    (hside : ∀ z, PSD d (sideSlack τ (fun u ↦ f (z, u)) (r z) m))
    (hterm : 4 ≤ r false + r true +
      2 * (((tips τ univ).filter
        (fun v ↦ f (false, v) ≠ f (true, v))).card : ℝ)) :
    PSD d (SubtourSquares.subtourResidual (chainMoment τ m) f) := by
  let c : ℝ := r false + r true +
    2 * (((tips τ univ).filter
      (fun v ↦ f (false, v) ≠ f (true, v))).card : ℝ) - 4
  have h0 := joint_psd τ false (hside false) hm
  have h1 := joint_psd τ true (hside true) hm
  have hchain := chainMoment_psd τ hm
  have hc : 0 ≤ c := by dsimp only [c]; linarith
  have hsum := psd_add (psd_add h0 h1) (psd_mul_nonneg hchain hc)
  have hhalf := psd_mul_nonneg hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have heq :
      SubtourSquares.subtourResidual (chainMoment τ m) f =
        fun S ↦ (1 / 2 : ℝ) *
          ((joint τ false (sideSlack τ (fun u ↦ f (false, u)) (r false) m) m S +
            joint τ true (sideSlack τ (fun u ↦ f (true, u)) (r true) m) m S) +
           c * chainMoment τ m S) := by
    funext S
    rw [subtourResidual_chainMoment_eq τ m hτzero f r S]
  rw [heq]
  exact hhalf

#print axioms subtourResidual_chainMoment_eq
#print axioms subtourResidual_chainMoment_psd

end

end TerminalChains
