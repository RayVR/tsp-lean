import CyclicBoundaries
import LayerMetric

/-!
# A separate cyclic order for each selected edge

Move only the root end of each selected edge. All projected prices
and vertex degrees stay fixed. Each layer pays for the changes at its root.
-/

namespace RailBridge.Layers
open Finset
noncomputable section

open Equiv
variable {V E I : Type} [DecidableEq V] {r : V} {g : E → V × V} {p : E → Perm I}
    {d : ℕ}

private def place (r : V) (a : Perm I) (i : I) (v : V) : I × V :=
  (if v = r then a i else i, v)

/-- An edge retains its layer index at each nonroot end. -/
def rewire (g : E → V × V) (r : V) (p : E → Perm I) (x : I × E) : (I × V) × (I × V) :=
  (place r (p x.2) x.1 (g x.2).1,place r (p x.2) x.1 (g x.2).2)

theorem rewire_simple (r : V) (p : E → Perm I)
    (hi : Function.Injective (fun e => s((g e).1,(g e).2))) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    Function.Injective (fun x => s((rewire g r p x).1,(rewire g r p x).2)) := by
  rintro ⟨i,e⟩ ⟨j,a⟩ he
  have hea : e = a := hi (congrArg (Sym2.map Prod.snd) he)
  subst a
  rcases Sym2.eq_iff.mp he with ⟨h,_⟩|⟨h,_⟩
  · have h' := congrArg Prod.fst h
    by_cases hx : (g e).1 = r <;> simp [rewire,place,hx] at h' <;> rw [h']
  exact (hl e (congrArg Prod.snd h)).elim

variable [Fintype I]

private theorem place_sum (q : I × V → ℕ) (r v : V) (a : Perm I) :
    ∑ i, q (place r a i v) = ∑ i, q (i,v) := by
  by_cases hv : v = r
  · simpa [place,hv] using Equiv.sum_comp a (fun i => q (i,v))
  simp [place,hv]

variable [Fintype E]

theorem rewire_regular [Fintype V] (r : V) (p : E → Perm I)
    (hr : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (q : I × V → ℕ) :
    (∑ x, (q (rewire g r p x).1 + q (rewire g r p x).2)) = 2*d * ∑ y, q y := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [rewire,sum_add_distrib,place_sum]
  rw [← sum_add_distrib,hr (fun v => ∑ i, q (i,v)),Fintype.sum_prod_type,sum_comm (s := univ)
    (t := univ) (f := fun v i => q (i,v))]

theorem rewire_price [DecidableEq I] (r : V) (p : E → Perm I) (g : E → V × V)
    {c : V → V → ℝ} (cd : ∀ i, c i i = 0) :
    (∑ x, price r c (rewire g r p x).1 (rewire g r p x).2) =
      (Fintype.card I : ℝ) * ∑ e, c (g e).1 (g e).2 := by
  have he (i : I) (e) :
      price r c (rewire g r p (i,e)).1 (rewire g r p (i,e)).2 = c (g e).1 (g e).2 := by
    rw [price_eq cd]
    by_cases ha : (g e).1 = r <;> by_cases hb : (g e).2 = r <;> simp [rewire,place,ha,hb,cd]
  simp [Fintype.sum_prod_type,he]

variable {S : Finset E}

omit [Fintype I] in
theorem layer_bounds
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary g f)
    (hs : S.card = d) (hr : ∀ e ∈ S, (g e).1 = r ∨ (g e).2 = r)
    (hp : ∀ e ∉ S, p e = 1) (f : I × V → Bool) (i : I) :
    (∑ e ∈ S, jump (f (i,r)) (f (p e i,r))) ≤ boundary (fun e => rewire g r p (i,e)) f ∧
    ∀ v, d * jump (f (i,v)) (f (i,r)) ≤ boundary (fun e => rewire g r p (i,e)) f := by
  classical
  let t (v) := f (i,v)
  let B (e) := jump (f (rewire g r p (i,e)).1) (f (rewire g r p (i,e)).2)
  have h0 (e) (he : e ∉ S) : B e = jump (t (g e).1) (t (g e).2) := by
    simp [B,t,rewire,place,hp e he]
  by_cases ht : PathSubtour.Nonconstant t
  · have h : boundary g t ≤ (∑ e, B e) + S.card := by
      rw [show S.card = ∑ e, if e ∈ S then 1 else 0 by simp [← card_filter],← sum_add_distrib]
      apply sum_le_sum
      intro e _
      by_cases he : e ∈ S
      · rw [if_pos he]
        unfold jump
        split <;> omega
      simp [h0 _ he,he]
    have hd : d ≤ ∑ e, B e := by have := hc _ ht; omega
    constructor
    · refine le_trans ?_ hd
      rw [← hs,show S.card = ∑ _ ∈ S, 1 by simp]
      apply sum_le_sum
      intro e _
      unfold jump
      split <;> decide
    · intro v
      exact le_trans (by unfold jump; split <;> simp) hd
  have hf (v) : f (i,v) = f (i,r) := by
    exact by_contradiction fun hh => ht ⟨v,r,hh⟩
  constructor
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := B) (subset_univ S)
      (fun _ _ _ => Nat.zero_le _))
    apply sum_le_sum
    intro e he
    rcases hr e he with ha|ha
    · have hb : (g e).2 ≠ r := fun h => hl _ (ha.trans h.symm)
      simp only [B,rewire,place,hb,ha,if_true,if_false,hf]
      simp [jump,eq_comm]
    have hb : (g e).1 ≠ r := fun h => hl _ (h.trans ha.symm)
    simp [B,rewire,place,hb,ha,hf]
  · intro v
    simp [hf,jump]

private theorem two_changes {a : Perm I} (ha : CyclicOrder a)
    {f : I → Bool} (hf : PathSubtour.Nonconstant f) : 2 ≤ ∑ i, jump (f i) (f (a i)) := by
  let u (i) : ℕ := if f i = false ∧ f (a i) = true then 1 else 0
  have ht (i) : 2 * u i + (f i).toNat = jump (f i) (f (a i)) + (f (a i)).toNat := by
    unfold u
    cases f i <;> cases f (a i) <;> decide
  have he := sum_congr (s₁ := univ) rfl (fun i _ => ht i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,Equiv.sum_comp a (fun i => (f i).toNat)] at he
  by_contra! hh
  have h0 : ∑ i, jump (f i) (f (a i)) = 0 := by omega
  obtain ⟨i,j,hij⟩ := hf
  apply hij
  apply ha
  intro k
  have h := Nat.le_trans (single_le_sum (f := fun i => jump (f i) (f (a i)))
    (fun _ _ => Nat.zero_le _) (mem_univ k)) h0.le
  by_contra hn
  simp [jump,hn] at h

theorem rewire_cut
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary g f)
    (hs : S.card = d) (hr : ∀ e ∈ S, (g e).1 = r ∨ (g e).2 = r)
    (hp : ∀ e ∉ S, p e = 1) (ho : ∀ e ∈ S, CyclicOrder (p e))
    (f : I × V → Bool) (hf : PathSubtour.Nonconstant f) :
    2*d ≤ boundary (rewire g r p) f := by
  let R (i) := f (i,r)
  have he : boundary (rewire g r p) f =
      ∑ i, boundary (fun e => rewire g r p (i,e)) f := Fintype.sum_prod_type _
  rw [he]
  by_cases hR : PathSubtour.Nonconstant R
  · have hsum : 2*d = ∑ _ ∈ S, 2 := by simp [hs,mul_comm]
    rw [hsum]
    apply le_trans (sum_le_sum fun e he => two_changes (ho e he) hR)
    rw [sum_comm]
    exact sum_le_sum fun i _ => (layer_bounds hl hc hs hr hp f i).1
  have hsame (i j) : R i = R j := by_contradiction fun h => hR ⟨i,j,h⟩
  have hsplit : ∃ i, PathSubtour.Nonconstant (fun v => f (i,v)) := by
    by_contra! hh
    obtain ⟨⟨i,u⟩,⟨j,v⟩,h⟩ := hf
    have hu : f (i,u) = R i := by_contradiction fun h => hh i ⟨u,r,h⟩
    have hv : R j = f (j,v) := by_contradiction fun h => hh j ⟨r,v,h⟩
    exact h (hu.trans ((hsame i j).trans hv))
  obtain ⟨i,hi⟩ := hsplit
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  have hplace (e v) : f (place r (p e) i v) = f (i,v) := by
    by_cases h : v = r
    · subst v
      simp only [place,if_true]
      exact hsame _ _
    simp [place,h]
  simpa only [boundary,rewire,hplace] using hc _ hi

#print axioms rewire_cut
#print axioms rewire_price

end
end RailBridge.Layers
