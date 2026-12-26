import RewiredLayers

/-!
# Expansion in a graph of copies

A split layer contributes at least half the minimum cut.
The two cyclic orders control the number of roots on the smaller side.
Both estimates use the same edge boundary.
-/

namespace RailBridge.Layers
open Finset
noncomputable section

open Equiv

/-- At most K times the cut size on one side of each cut. -/
def Expands {V E : Type} [Fintype V] [Fintype E] (g : E → V × V) (K : ℕ) : Prop :=
  ∀ f : V → Bool, ∃ b : Bool, (∑ v, jump (f v) b) ≤ K * boundary g f

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V]
    {m d : ℕ} {r : V} {g : E → V × V} {S : Finset E} {p : E → Perm I}

private theorem expand_from_roots (hd : 0 < d)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary g f)
    (hs : S.card = d) (hr : ∀ e ∈ S, (g e).1 = r ∨ (g e).2 = r)
    (hp : ∀ e ∉ S, p e = 1)
    (hroot : ∀ t : I → Bool, ∃ b : Bool, (∑ i, jump (t i) b) ≤
      32 * ∑ i, ∑ e ∈ S, jump (t i) (t (p e i))) :
    Expands (rewire g r p) (33 * Fintype.card V) := by
  intro f
  let B (i) := boundary (fun e => rewire g r p (i,e)) f
  let R (i) := f (i,r)
  obtain ⟨b,hb⟩ := hroot R
  have hR : (∑ i, jump (R i) b) ≤ 32 * ∑ i, B i :=
    hb.trans (Nat.mul_le_mul_left _ (sum_le_sum fun i _ => (layer_bounds hl hc hs hr hp f i).1))
  have h (i v) : jump (f (i,v)) b ≤ B i + jump (R i) b := by
    have h' : d * jump (f (i,v)) (R i) ≤ B i := (layer_bounds hl hc hs hr hp f i).2 v
    have h'' := (Nat.le_mul_of_pos_left _ hd).trans h'
    have htri (x y z : Bool) : jump x z ≤ jump x y + jump y z := by
      cases x <;> cases y <;> cases z <;> decide
    exact (htri _ _ _).trans (Nat.add_le_add_right h'' _)
  refine ⟨b,?_⟩
  rw [Fintype.sum_prod_type,show boundary (rewire g r p) f = ∑ i, B i from Fintype.sum_prod_type _]
  apply (sum_le_sum fun i _ => sum_le_sum fun v _ => h i v).trans
  simp only [sum_const,card_univ,smul_eq_mul,← mul_sum,sum_add_distrib]
  rw [mul_comm 33,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

omit [Fintype E] in
private theorem root_bound {σ τ : Perm I} {a b : E} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hpa : p a = σ) (hpb : p b = τ)
    (h : ∀ t : I → Bool, ∃ c : Bool, (∑ i, jump (t i) c) ≤
      32 * ((∑ i, jump (t i) (t (σ i))) + ∑ i, jump (t i) (t (τ i)))) (t : I → Bool) :
    ∃ c : Bool, (∑ i, jump (t i) c) ≤ 32 * ∑ i, ∑ e ∈ S, jump (t i) (t (p e i)) := by
  obtain ⟨c,hc⟩ := h t
  refine ⟨c,hc.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [← sum_add_distrib,← hpa,← hpb]
  apply sum_le_sum
  intro i _
  exact add_le_sum (f := fun e => jump (t i) (t (p e i))) (fun _ _ => Nat.zero_le _) ha hb hab

/-- Wire half the root edges through full cycles. The expansion factor
depends on the initial order. It is independent of the number of copies. -/
theorem expanding_orders (hd : 0 < d) (hm : 2 ≤ m) (r : V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary g f) :
    ∃ p : E → Perm (Fin m),
      (∀ f : Fin m × V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary (rewire g r p) f) ∧
      (2 ≤ d → Expands (rewire g r p) (33 * Fintype.card V)) := by
  classical
  let T := univ.filter fun e => (g e).1 = r ∨ (g e).2 = r
  have ht : T.card = 2*d := by
    have he := hr (fun v => if v = r then 1 else 0)
    rw [sum_ite_eq',if_pos (mem_univ _),mul_one] at he
    unfold T
    rw [← he,card_filter]
    apply sum_congr rfl
    intro e _
    by_cases h : (g e).1 = r
    · have h' : (g e).2 ≠ r := fun he => hl _ (h.trans he.symm)
      simp [h,h']
    simp [h]
  obtain ⟨S,hsub,hs⟩ := exists_subset_card_eq (show d ≤ T.card by omega)
  have hS (e) (he : e ∈ S) := (mem_filter.mp (hsub he)).2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨σ,τ,hσ,hτ,ht⟩ := expanding_cycles hm
  let p (e) := if e ∈ S then if e = a then σ else τ else 1
  have hp (e) (he : e ∉ S) : p e = 1 := by simp [p,he]
  have hcyc (e) (he : e ∈ S) : CyclicOrder (p e) := by
    by_cases h : e = a <;> simp only [p,he,h,ha,if_true,if_false] <;> assumption
  refine ⟨p,rewire_cut hl hc hs hS hp hcyc,?_⟩
  intro h2
  obtain ⟨b,hb,hba⟩ := exists_mem_ne (show 1 < S.card by omega) a
  exact expand_from_roots hd hl hc hs hS hp
    (root_bound ha hb hba.symm (by simp [p,ha]) (by simp [p,hb,hba]) ht)

#print axioms expanding_orders

end
end RailBridge.Layers
