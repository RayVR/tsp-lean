import WireAnchors

/-!
# Copies at each vertex of a block

A child keeps two groups of points. The parent uses the first group at its adjacent end.
It keeps the second group for the next level. This rule uses a constant number of groups at all depths.
The sum includes each point in a child at most one time.
-/

namespace DirectedGap
namespace Slots

open Finset

noncomputable section

variable {V U W : Type} {r d : ℕ} [NeZero d]

private def site (e : V ≃ Fin r × U) (i : Bool → Fin r) :
    Ends V ⊕ Bool → Fin r × (U ⊕ Bool)
  | .inl (.inl b) => (i b,.inr false)
  | .inl (.inr v) => ((e v).1,.inl (e v).2)
  | .inr b => (i b,.inr true)

private theorem site_inj (e : V ≃ Fin r × U) (i : Bool → Fin r)
    (hi : Function.Injective i) : Function.Injective (site e i) := by
  rintro ((_|_)|_) ((_|_)|_) h <;> simp only [site,Prod.mk.injEq,Sum.inl.injEq,
    Sum.inr.injEq,reduceCtorEq,and_true,and_false] at h ⊢
  · exact hi h
  · exact e.injective (Prod.ext h.1 h.2)
  · exact hi h

private def indexAt (x : Ends V ⊕ Bool) (j : Fin d) : Option Bool :=
  match x with
  | .inl (.inl b) => if j = 0 then some b else none
  | _ => none

private theorem marked {x : Ends V ⊕ Bool} {j : Fin d} {b : Bool}
    (h : indexAt x j = some b) : x = .inl (.inl b) ∧ j = 0 := by
  rcases x with ((_ | _) | _) <;> simp [indexAt] at h
  simp [h.1,h.2]

private def point (e : V ≃ Fin r × U) (i : Bool → Fin r)
    (Q : ∀ _ : Fin r, (U ⊕ Bool) × Fin d ↪ W)
    (z : (Ends V ⊕ Bool) × Fin d) : Ends (Fin r × W) :=
  match indexAt z.1 z.2 with
  | some b => .inl b
  | none => .inr ((site e i z.1).1,Q (site e i z.1).1 ((site e i z.1).2,z.2))

private theorem point_inj (e : V ≃ Fin r × U) (i : Bool → Fin r)
    (hi : Function.Injective i) (Q : ∀ _ : Fin r, (U ⊕ Bool) × Fin d ↪ W) :
    Function.Injective (point e i Q) := by
  rintro ⟨x,j⟩ ⟨y,k⟩ h
  simp only [point] at h
  split at h <;> split at h
  · rename_i b hb _ t ht
    obtain ⟨rfl,rfl⟩ := marked hb
    obtain ⟨rfl,rfl⟩ := marked ht
    rw [Sum.inl.inj h]
  · contradiction
  · contradiction
  · obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Sum.inr.inj h)
    rw [h₁] at h₂
    obtain ⟨h₃,h₄⟩ := Prod.mk.inj ((Q _).injective h₂)
    exact Prod.ext (site_inj e i hi (Prod.ext h₁ h₃)) h₄

private def toll (H : ℝ) : Ends V ⊕ Bool → ℝ
  | .inl (.inr _) => 0
  | _ => H

private theorem toll_sum [Fintype V] (d : ℕ) (H : ℝ) :
    (∑ x : Ends V ⊕ Bool, ∑ _ : Fin d, toll H x) = 4*d*H := by
  simp [Fintype.sum_sum_type,toll,Fintype.sum_bool]
  ring

/-- The two groups of points bound the cost of a block with an arbitrary number of children. -/
theorem extend [Fintype U] [Fintype V] (e : V ≃ Fin r × U) (i : Bool → Fin r)
    (hi : Function.Injective i)
    (A : U ⊕ Bool → W) (a : Ends V ⊕ Bool → Ends (Fin r × W))
    (ha : ∀ b, a (.inl (.inl b)) = .inl b)
    (hi' : ∀ v, a (.inl (.inr v)) = .inr ((e v).1,A (.inl (e v).2)))
    (hs : ∀ b, a (.inr b) = .inl b)
    (c : Ends (Fin r × W) → Ends (Fin r × W) → ℝ)
    (h0 : ∀ u, c u u = 0) (hc : ∀ u v, 0 ≤ c u v)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    {C H : ℝ} (hH : 0 ≤ H)
    (hh : ∀ b t, c (.inl b) (.inr (i b,A (.inr t))) +
      c (.inr (i b,A (.inr t))) (.inl b) ≤ H)
    (hq : ∀ k : Fin r, ∃ Q : (U ⊕ Bool) × Fin d ↪ W,
      (∀ u, Q (.inl u,0) = A (.inl u)) ∧
      (∑ x, ∑ j, (c (.inr (k,Q (x,j))) (.inr (k,A x)) +
        c (.inr (k,A x)) (.inr (k,Q (x,j))))) ≤ C) :
    ∃ P : (Ends V ⊕ Bool) × Fin d ↪ Ends (Fin r × W),
      (∀ v, P (.inl v,0) = a (.inl v)) ∧
      (∑ x, ∑ j, (c (P (x,j)) (a x) + c (a x) (P (x,j)))) ≤ (r:ℝ)*C + 4*d*H := by
  classical
  choose Q hQ hcost using hq
  let P := (⟨point e i Q,point_inj e i hi Q⟩ : (Ends V ⊕ Bool) × Fin d ↪ _)
  let g (z : Fin r × (U ⊕ Bool)) (j : Fin d) :=
    c (.inr (z.1,Q z.1 (z.2,j))) (.inr (z.1,A z.2)) +
    c (.inr (z.1,A z.2)) (.inr (z.1,Q z.1 (z.2,j)))
  have hg (z j) : 0 ≤ g z j := add_nonneg (hc _ _) (hc _ _)
  have hcharge (x : Ends V ⊕ Bool) :
      c (a x) (.inr ((site e i x).1,A (site e i x).2)) +
      c (.inr ((site e i x).1,A (site e i x).2)) (a x) ≤ toll H x := by
    rcases x with ((b|v)|b)
    · rw [ha]
      exact hh _ _
    · simp [hi',site,toll,h0]
    · rw [hs]
      exact hh _ _
  have hpoint (x : Ends V ⊕ Bool) (j : Fin d) :
      c (P (x,j)) (a x) + c (a x) (P (x,j)) ≤ g (site e i x) j + toll H x := by
    simp only [P,Function.Embedding.coeFn_mk,point]
    split
    · rename_i b hb
      obtain ⟨rfl,rfl⟩ := marked hb
      rw [ha,h0,zero_add]
      exact add_nonneg (hg _ _) hH
    · let w : Ends (Fin r × W) := .inr ((site e i x).1,A (site e i x).2)
      let u : Ends (Fin r × W) :=
        .inr ((site e i x).1,Q (site e i x).1 ((site e i x).2,j))
      change c u (a x) + c (a x) u ≤ (c u w + c w u) + _
      have hw : c (a x) w + c w (a x) ≤ toll H x := hcharge x
      linarith only [hw,htri u w (a x),htri (a x) w u]
  refine ⟨P,?_,?_⟩
  · rintro (b|v) <;> simp [P,point,indexAt,site,ha,hi',hQ]
  calc
    _ ≤ ∑ x, ∑ j, (g (site e i x) j + toll H x) :=
      sum_le_sum fun x _ => sum_le_sum fun j _ => hpoint x j
    _ = (∑ x, ∑ j, g (site e i x) j) + 4*d*H := by
      simp only [sum_add_distrib,toll_sum]
    _ ≤ (∑ z, ∑ j, g z j) + 4*d*H := by
      gcongr
      let f := fun z => ∑ j, g z j
      have hmap := sum_image (s := univ) (f := f) (site_inj e i hi).injOn
      exact hmap.symm.le.trans (sum_le_univ_sum_of_nonneg fun z =>
        sum_nonneg fun j _ => hg z j)
    _ ≤ _ := by
      rw [Fintype.sum_prod_type]
      gcongr
      exact (sum_le_sum (s := univ) fun k _ => hcost k).trans (by simp)

end
end Slots
end DirectedGap
