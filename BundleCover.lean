import BundleRotation
import BundleCoupling

/-!
# Simultaneous substitution at uniform pairs

Keep every count of every exterior side. Repeat each exterior row
twice. The resulting list works for any bundle sizes and orders.
-/

namespace RailBridge.Bundle

open Finset CutParityLaw Subdivision.LineCore
noncomputable section
local notation "𝔽" => ZMod 2

variable {I J : Type} [Fintype J] [Nonempty J] {k : ℕ}

/-- The exterior uses every odd pair equally often. The other two
ports can have multiplicity zero or two. -/
def UniformPairs (R : Equiv.Perm (I × Bool)) (c : J → I × Bool → ℕ) : Prop :=
  ∀ i, ∃ t : J → Pattern, Projects (fun _ => 1 / (Fintype.card J : ℝ)) t (corner 0) ∧
    ∀ j s, (c j (i,s) : 𝔽) = (if parity (t j) (if s then 2 else 0) then 1 else 0) ∧
           (c j (R.symm (i,s)) : 𝔽) = (if parity (t j) (if s then 3 else 1) then 1 else 0)

private theorem local_total {t : J → Pattern}
    (ht : Projects (fun _ => 1 / (Fintype.card J : ℝ)) t (corner 0))
    (hj : Fintype.card J = 3*k)
    (q : Fin 3 → 𝔽) (hq : (∑ j, if q j = 1 then 1 else 0 : ℕ) = 2) :
    (∑ x : J × Bool, if q (chooseRow (t x.1) x.2).1 = 1 then 1 else 0 : ℕ) = 2*(2*k) := by
  have he : (∑ r : Row, if q r.1 = 1 then 1 else 0 : ℕ) = 8 := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp_rw [hq]
    simp
  have hh := repeat_pairs ht (fun r => if q r.1 = 1 then 1 else 0)
  rw [he,hj] at hh
  omega

variable [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] {R : Equiv.Perm (I × Bool)} {c : J → I × Bool → ℕ}

/-- Each interval is one cyclic order with the last side removed.
The two orders for a label need not agree. -/
theorem UniformPairs.expand (hu : UniformPairs R c)
    (hj : Fintype.card J = 3*k) (hR : ∀ p, p.1 ≠ (R p).1)
    (hc : ∀ j, Connected (fun p => (p.1,(R p).1)) (univ.filter fun p => 0 < c j p))
    (hm : ∀ j p, c j p ≤ 2) (hb : ∀ p, ∑ j, c j p ≤ 2*k)
    (P : ∀ i, Bool → Equiv.Perm (V i)) (a : ∀ i, Bool → V i)
    (h : ∀ i s (u : V i → Bool), PathSubtour.Nonconstant u →
      ∃ v, u v = true ∧ u (P i s v) = false) :
    SplitCover (rotation R P a) (2*k) := by
  choose t ht hp using hu
  choose f q hz hm' hb' hc' hq he using fun i => interval_rows (P i) (a i) (h i)
  let r (x : J × Bool) (i : I) := chooseRow (t i x.1) x.2
  let g (x : J × Bool) := place a (fun i => f i (r x i)) (c x.1)
  have hrot := rotation_ne R P a hR h
  have hbit (x : J × Bool) (i) (v : V i) (s) :
      portBit (rotation R P a) (g x) (⟨i,v⟩,s) = if q i (r x i).1 v = 1 then 1 else 0 := by
    apply place_bit R P a _ _ (fun j => hz j (r x j)) _ _ _ (r x i) _ _ _ (he i _ s v)
    · rw [(hp i x.1 s).1]
      obtain ⟨h₀,_,h₂,_⟩ := choose_ports _ (proper_pair (ht i) x.1) x.2
      cases s <;> simp [r,h₀,h₂]
    rw [(hp i x.1 s).2]
    obtain ⟨_,h₁,_,h₃⟩ := choose_ports _ (proper_pair (ht i) x.1) x.2
    cases s <;> simp [r,h₁,h₃]
  have hd : Fintype.card (J × Bool) = 3*(2*k) := by
    rw [Fintype.card_prod,hj,Fintype.card_bool]
    ring
  let e := (Fintype.equivFinOfCardEq hd).symm
  refine ⟨fun j => g (e j),?_,?_,?_,?_,?_⟩
  · rintro j ⟨i,v⟩
    rw [even_iff_bits hrot,hbit,hbit]
  · rintro ⟨i,v⟩
    rw [← portTotal_eq hrot,portTotal,e.sum_comp
      (fun x => portBit (rotation R P a) (g x) (⟨i,v⟩,false))]
    simp_rw [hbit]
    exact (local_total (ht i) hj (fun j => q i j v) (hq i v)).ge
  · intro j
    exact place_connected R P a _ _ (hc (e j).1)
      (fun i => hz i (r (e j) i)) (fun i => hc' i (r (e j) i))
  · rintro j ⟨⟨i,v⟩,s⟩
    by_cases hv : v = a i s
    · simpa [g,place,hv,hz] using hm (e j).1 (i,s)
    simpa [g,place,hv] using hm' i (r (e j) i) (v,s)
  rintro ⟨⟨i,v⟩,s⟩
  rw [e.sum_comp (fun x => g x (⟨i,v⟩,s))]
  by_cases hv : v = a i s
  · simp only [g,place,hv,hz,if_true,zero_add,Fintype.sum_prod_type,sum_const,
      card_univ,Fintype.card_bool,smul_eq_mul,← mul_sum]
    exact Nat.mul_le_mul_left 2 (hb _)
  have hh := repeat_pairs (ht i) (fun y => f i y (v,s))
  rw [hj] at hh
  have hh' := Nat.mul_le_mul_left (3*k) (hb' i (v,s))
  simp only [g,place,hv,if_false,add_zero,r]
  omega

#print axioms UniformPairs.expand

end
end RailBridge.Bundle
