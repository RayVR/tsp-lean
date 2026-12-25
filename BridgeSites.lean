import PathExchanges

/-!
# Two opposite shortcuts at a bridge

The two end steps can change to a pair of shortcuts. Each shortcut uses
a different inner city. Reserve the end steps before the path exchanges.
-/

namespace RailBridge.Subdivision.Triangles

open Finset CircuitSwitch

variable {I : Type} {R : Equiv.Perm (I × Bool)} {n : ℕ}

/-- The first choice uses the end step at each port. The second joins the paths. -/
def bridgeSite (R : Equiv.Perm (I × Bool)) (n : ℕ) (p : I × Bool) : Fin 4 → City I (n+2) :=
  ![inner n p, tip _ (R p), inner n (R p), tip _ p]

theorem bridgeSite_injective (hR : ∀ p, p.1 ≠ (R p).1) (p : I × Bool) :
    Function.Injective (bridgeSite R n p) := by
  have he (q : I × Bool) : inner n q ≠ tip (n+2) q := by
    obtain ⟨i,b⟩ := q
    cases b <;> simp [inner,tip,Fin.ext_iff]
  have h (a b : City I (n+2)) (ha : a.1 = p.1) (hb : b.1 = (R p).1) : a ≠ b :=
    fun hh => hR p (ha.symm.trans ((congrArg Prod.fst hh).trans hb))
  intro a b
  fin_cases a <;> fin_cases b <;> simp [bridgeSite,he,Ne.symm (he p),Ne.symm (he (R p))] <;>
    first | exact h _ _ rfl rfl | exact (h _ _ rfl rfl).symm

theorem bridge_delta (p : I × Bool) (c : City I (n+2) → City I (n+2) → ℝ)
    (hs : ∀ u v, c u v = c v u) :
    pairDelta (bridgeSite R n p) c =
      c (inner n p) (tip _ (R p)) + c (inner n (R p)) (tip _ p) -
        (c (tip _ p) (inner n p) + c (tip _ (R p)) (inner n (R p))) := by
  simp [pairDelta,pairPrice,bridgeSite,hs (inner n p) (tip _ p),
    hs (inner n (R p)) (tip _ (R p))]

variable [DecidableEq I]

namespace CapRow

/-- At a port in this set, the bridge uses the end step. -/
def ends (R : Equiv.Perm (I × Bool)) (T : Finset (I × Bool)) := T ∪ T.image R

@[simp]
theorem mem_ends {T : Finset (I × Bool)} {p} :
    p ∈ ends R T ↔ p ∈ T ∨ R.symm p ∈ T := by
  simp [ends,Equiv.apply_eq_iff_eq_symm_apply]

/-- The three consecutive steps must avoid the steps for the bridges. -/
def freeAt (d : CapRow R) (T : Finset (I × Bool)) (n : ℕ) (i : I) (t : ℕ) : Prop :=
  d.permits n i t ∧ ((i,false) ∈ ends R T → 1 < t) ∧ ((i,true) ∈ ends R T → t < n)

private theorem fits_ends (d : CapRow R) (T : Finset (I × Bool)) (i : I)
    (ht : ∀ p ∈ ends R T, d.y p = 0)
    {S : Finset ℕ} (h : Spaced S) (hp : ∀ t ∈ S, d.freeAt T n i t)
    (c : City I (n+2) → City I (n+2) → ℝ) (hc : ∀ u v, c u v = c v u)
    (hn : ∀ u v, 0 ≤ c u v) :
    (if d.merges i then jump R c i 0 + jump R c i 1 else 0) +
      ((∑ t ∈ S, (leg R c i t + leg R c i (t+1) + leg R c i (t+2))) +
        ∑ b : Bool, if (i,b) ∈ ends R T then c (tip _ (i,b)) (inner n (i,b)) else 0) ≤
      d.price c i := by
  let z (b : Bool) := if b then n+2 else 1
  let H := univ.filter fun b => (i,b) ∈ ends R T
  have he : (∑ b : Bool, if (i,b) ∈ ends R T then c (tip _ (i,b)) (inner n (i,b)) else 0) =
      ∑ a ∈ H.image z, leg R c i a := by
    have hi : Function.Injective z := by
      intro b e
      cases b <;> cases e <;> simp [z]
    rw [sum_image hi.injOn,← sum_filter]
    apply sum_congr rfl
    intro b _
    obtain ⟨_,_,hl,hr,_⟩ := ends_cost R c hc i
    cases b
    · exact hl.symm
    exact hr.symm
  rw [he]
  apply d.fits i h (fun t ha => (hp t ha).1) _ _ _ c hn
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    have hy := ht _ (mem_filter.mp hb).2
    cases b <;> simp [z,straight,hy,show 1 ≠ n+3 by omega,show 1 ≠ n+2 by omega]
  intro t ht' a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  have hm := (mem_filter.mp hb).2
  cases b
  · exact Or.inl ((hp t ht').2.1 hm)
  exact Or.inr (Nat.add_lt_add_right ((hp t ht').2.2 hm) 2)

variable [Fintype I]

theorem bridge_prices (R : Equiv.Perm (I × Bool)) (T : Finset (I × Bool))
    (ht : ∀ p ∈ T, R p ∉ T) (w : I × Bool → ℝ) :
    (∑ p ∈ T, (w p + w (R p))) = ∑ p, if p ∈ ends R T then w p else 0 := by
  have hd : Disjoint T (T.image R) := by
    rw [disjoint_left]
    intro p hp hm
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
    exact ht q hq hp
  simp only [sum_ite_mem,univ_inter,ends,sum_union hd,sum_image R.injective.injOn,sum_add_distrib]

theorem fits_bridges (d : CapRow R) (T : Finset (I × Bool))
    (ht : ∀ p ∈ ends R T, d.y p = 0) (hd : ∀ p ∈ T, R p ∉ T)
    {S : I → Finset ℕ} (h : ∀ i, Spaced (S i)) (hp : ∀ i t, t ∈ S i → d.freeAt T n i t)
    (c : City I (n+2) → City I (n+2) → ℝ) (hc : ∀ u v, c u v = c v u)
    (hn : ∀ u v, 0 ≤ c u v) :
    (∑ i, if d.merges i then jump R c i 0 + jump R c i 1 else 0) +
      ((∑ i, ∑ t ∈ S i, (leg R c i t + leg R c i (t+1) + leg R c i (t+2))) +
        ∑ p ∈ T, pairPrice (bridgeSite R n p) false c) ≤ ∑ i, d.price c i := by
  have he (p) : pairPrice (bridgeSite R n p) false c =
      c (tip _ p) (inner n p) + c (tip _ (R p)) (inner n (R p)) := by
    simp [bridgeSite,pairPrice,hc (inner n p) (tip _ p),hc (inner n (R p)) (tip _ (R p))]
  simp_rw [he]
  rw [bridge_prices R T hd (fun p => c (tip _ p) (inner n p)),Fintype.sum_prod_type,
    ← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => d.fits_ends T i ht (h i) (hp i) c hc hn

end CapRow

end RailBridge.Subdivision.Triangles
