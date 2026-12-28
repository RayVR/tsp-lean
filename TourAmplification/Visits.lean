import TourAmplification.Minimum

/-!
# Odd visits to specified incidences

A new copy of a vertex must have odd degree. The degree at the old
copy changes parity to compensate. The two copies have the same
image after projection. A cut in the split graph sees one change
for each new copy that it separates from the old copy.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section


namespace Visits
variable {V E I J : Type} [Fintype E] [Fintype J]
    {c : J → V} {g : E → (V ⊕ J) × (V ⊕ J)}
    {t : I → V} {x w : E → ℝ} {p A : I → ℝ}

/-- Identify each new copy with its specified city. -/
def project (c : J → V) (g : E → (V ⊕ J) × (V ⊕ J)) (e : E) : V × V :=
  ((Sum.elim id c) (g e).1, (Sum.elim id c) (g e).2)

/-- The pairs that prescribe odd degrees. -/
def copies (c : J → V) (j : J) : (V ⊕ J) × (V ⊕ J) :=
  (.inl (c j), .inr j)

/-- Test the cut parities before identification. -/
def Accepts (c : J → V) (g : E → (V ⊕ J) × (V ⊕ J)) (m : E → ℕ) (s t : V) : Prop :=
  ∀ f, (crossing (copies c) (fun _ => 1) f + crossing g m f) % 2 =
    if f (.inl s) = f (.inl t) then 0 else 1

/-- The total probability of a state that needs an odd number of edges on the cut. -/
def need [Fintype I] (c : J → V) (t : I → V) (p : I → ℝ) (r : I)
    (f : V ⊕ J → Bool) : ℝ :=
  ∑ i, if crossing (copies c) (fun _ => 1) f % 2 =
    (if f (.inl (t r)) = f (.inl (t i)) then 0 else 1) then 0 else p i

variable {m : E → ℕ} {s u : V}

/-- Projection restores the required ends. -/
theorem Accepts.ends (h : Accepts c g m s u) : Ends (project c g) m s u 1 := by
  intro f
  simpa [copies,crossing,project,Function.comp_def] using h (f ∘ Sum.elim id c)

/-- Each new copy has odd degree. -/
theorem Accepts.odd [DecidableEq J] (h : Accepts c g m s u) (j : J) :
    Odd (crossing g m (Sum.elim (fun _ => false) (fun k => decide (k = j)))) := by
  let f : V ⊕ J → Bool := Sum.elim (fun _ => false) (fun k => decide (k = j))
  have h1 : crossing (copies c) (fun _ => 1) f = 1 := by
    simp [crossing,copies,f]
  have ht := h f
  rw [h1,if_pos (show f (.inl s) = f (.inl u) from rfl)] at ht
  rw [Nat.odd_iff]
  change crossing g m f % 2 = 1
  omega

variable [Fintype I]

private def network (c : J → V) (g : E → (V ⊕ J) × (V ⊕ J)) :=
  Sum.elim g (copies c)

private def initial (E J : Type) : E ⊕ J → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

private theorem price_eq (B : ℝ) (n : E ⊕ J → ℕ) :
    price (Sum.elim w fun _ => B) n =
      price w (n ∘ Sum.inl) + B * ∑ j : J, (n (.inr j) : ℝ) := by
  simp [price,Fintype.sum_sum_type,mul_sum]

private theorem original (n : E ⊕ J → ℕ) (hn : ∀ j, n (.inr j) = 0) :
    Ends (network c g) (initial E J + n) (.inl s) (.inl u) 1 ↔
      Accepts c g (n ∘ Sum.inl) s u := by
  unfold Ends Accepts
  refine forall_congr' fun f => ?_
  simp [network,crossing,initial,Fintype.sum_sum_type,hn,add_comm]

private theorem demand_eq (r : I) (f : V ⊕ J → Bool) :
    demand (network c g) (initial E J) r (Sum.inl ∘ t) p f = need c t p r f := by
  simp [demand,need,crossing,network,initial,Fintype.sum_sum_type]

private theorem mass_eq (f : V ⊕ J → Bool) :
    mass (network c g) (Sum.elim x fun _ => 0) f = mass g x f := by
  simp [mass,network,Fintype.sum_sum_type]

/-- Cut inequalities suffice for all destinations with the same specified visits.
The edges at a new copy can differ from one destination to another. -/
theorem bound [Fintype V] (r : I) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : ∀ e, 0 ≤ w e) (hx : ∀ e, 0 ≤ x e)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hcut : ∀ f, need c t p r f ≤ mass g x f)
    (ha : ∀ i n, Accepts c g n (t r) (t i) → A i ≤ price w n) :
    ∑ i, p i * A i ≤ ∑ e, x e * w e := by
  classical
  let B := ∑ i, |A i|
  have hb : 0 ≤ B := sum_nonneg fun i _ => abs_nonneg _
  have hL (e) : (network c g e).1 ≠ (network c g e).2 := by
    cases e with
    | inl e => exact hl e
    | inr j => simp [network,copies]
  have hW (e : E ⊕ J) : 0 ≤ Sum.elim w (fun _ => B) e := by
    cases e with
    | inl e => exact hw e
    | inr j => exact hb
  have hX (e : E ⊕ J) : 0 ≤ Sum.elim x (fun _ => 0) e := by
    cases e with
    | inl e => exact hx e
    | inr j => exact le_rfl
  have hC (f) : demand (network c g) (initial E J) r (Sum.inl ∘ t) p f ≤
      mass (network c g) (Sum.elim x fun _ => 0) f := by
    rw [demand_eq,mass_eq]
    exact hcut f
  have hA (i : I) (n : E ⊕ J → ℕ)
      (hn : Ends (network c g) (initial E J + n) (.inl (t r)) (.inl (t i)) 1) :
      A i ≤ price (Sum.elim w fun _ => B) n := by
    rw [price_eq]
    by_cases hz : ∀ j, n (.inr j) = 0
    · simpa [hz] using ha i _ ((original n hz).mp hn)
    push_neg at hz
    obtain ⟨j,hj⟩ := hz
    have h1 : 1 ≤ ∑ k : J, (n (.inr k) : ℝ) := by
      have h := single_le_sum (f := fun k : J => n (.inr k)) (fun _ _ => Nat.zero_le _) (mem_univ j)
      rw [← Nat.cast_sum]
      exact_mod_cast ((Nat.one_le_iff_ne_zero.mpr hj).trans h)
    have hi : A i ≤ B := (le_abs_self _).trans
      (single_le_sum (f := fun k => |A k|) (fun k _ => abs_nonneg _) (mem_univ i))
    exact hi.trans ((le_mul_of_one_le_right hb h1).trans
      (le_add_of_nonneg_left (sum_nonneg fun e _ => mul_nonneg (hw _) (Nat.cast_nonneg _))))
  have h := destination_bound r hL hW hX hp hs hC hA
  simpa [Fintype.sum_sum_type] using h

/-- Every integral choice gives the required probabilities on all cuts. -/
theorem necessary (r : I) (hp : ∀ i, 0 ≤ p i)
    {m : I → E → ℕ} (hn : ∀ i, Accepts c g (m i) (t r) (t i)) (f : V ⊕ J → Bool) :
    need c t p r f ≤ mass g (fun e => ∑ i, p i * m i e) f := by
  let n (i : I) : E ⊕ J → ℕ := Sum.elim (m i) fun _ => 0
  have ha (i : I) : Ends (network c g) (initial E J + n i)
      ((Sum.inl ∘ t) r) ((Sum.inl ∘ t) i) 1 :=
    (original (n i) (fun _ => rfl)).mpr (hn i)
  have h := demand_le_mean r hp ha f
  rw [demand_eq] at h
  simpa [mass,network,n,Fintype.sum_sum_type] using h

#print axioms bound
#print axioms necessary

end Visits
end
end TourAmplification
