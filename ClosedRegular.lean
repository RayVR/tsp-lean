import ShoreReplacement
import RegularGraphPoint

/-!
# Closed substitution

Regular four-port shores joined by a four-edge-connected quotient give a
subtour-feasible graph point.
-/

namespace CutParityLaw

open Finset RailBridge FractionalCuts

noncomputable section

variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]
    {V E : I → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Fintype (E i)]
    {e : B → (I × Fin 4) × (I × Fin 4)}
    {g : ∀ i, E i → V i × V i} {a : ∀ i, Fin 4 → V i}

omit [Fintype I] [DecidableEq I] in
private theorem regular_shore_sum (h : RegularShore (g i) (a i)) (q : V i → ℕ) :
    (∑ d, (q (g i d).1 + q (g i d).2)) + ∑ j, q (a i j) = 4 * ∑ v, q v := by
  have hr := h.close_properties.2.1 (fun v : Option (V i) => v.elim 0 q)
  simpa [close, Fintype.sum_sum_type] using hr

omit [DecidableEq I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
private theorem joined_boundary (z : (Σ i, V i) → Bool) :
    boundary (join g a e) z =
      (∑ i, crossing (g i) (fun _ => 1) (fun v => z ⟨i,v⟩)) +
        crossing e (fun _ => 1) (z ∘ locate a) := by
  rw [boundary,Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [join,crossing,Function.comp_apply,jump]
  have hb (x y : Bool) : (if x = y then 0 else 1) = if x ≠ y then 1 else 0 := by
    cases x <;> cases y <;> decide
  simp_rw [hb]

omit [DecidableEq I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
private theorem quotient_charge
    (hu : ∀ d : I × Fin 4 → ℕ,
      (∑ i, ∑ j, d (i,j)) = ∑ b, (d (e b).2 + d (e b).1))
    (hs : ∀ i, RegularShore (g i) (a i))
    (z : (Σ i, V i) → Bool) (y : I → Bool)
    (hy : ∀ i, y i = true ↔ ∃ v, z ⟨i,v⟩ = true) :
    crossing (lower e) (fun _ => 1) y ≤ boundary (join g a e) z := by
  let d : I × Fin 4 → ℕ := fun p => (y p.1 ^^ z (locate a p)).toNat
  have hp (b : B) :
      jump (y (e b).1.1) (y (e b).2.1) ≤
        d (e b).1 + d (e b).2 +
          jump (z (locate a (e b).1)) (z (locate a (e b).2)) := by
    simp only [d]
    cases y (e b).1.1 <;> cases y (e b).2.1 <;>
      cases z (locate a (e b).1) <;> cases z (locate a (e b).2) <;> decide
  have hq : boundary (lower e) y ≤
      (∑ i, ∑ j, d (i,j)) + crossing e (fun _ => 1) (z ∘ locate a) := by
    rw [hu d,boundary,crossing]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro b _
    simpa [lower,jump,Function.comp_apply,add_assoc,add_left_comm,add_comm] using hp b
  have hd : (∑ i, ∑ j, d (i,j)) ≤
      ∑ i, crossing (g i) (fun _ => 1) (fun v => z ⟨i,v⟩) := by
    apply sum_le_sum
    intro i _
    exact child_pays (hs i) (fun v => z ⟨i,v⟩) (y i) (hy i)
  rw [joined_boundary]
  have := hq.trans (add_le_add hd le_rfl)
  simpa [boundary,crossing,jump] using this

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
private theorem one_child_charge
    (hu : ∀ d : I × Fin 4 → ℕ,
      (∑ i, ∑ j, d (i,j)) = ∑ b, (d (e b).2 + d (e b).1))
    (hl : ∀ b, (lower e b).1 ≠ (lower e b).2)
    (hs : ∀ i, RegularShore (g i) (a i))
    (z : (Σ i, V i) → Bool) (i : I)
    (hy : ∀ j, ∃ v, z ⟨j,v⟩ = true) (hv : ∃ v, z ⟨i,v⟩ = false) :
    4 ≤ boundary (join g a e) z := by
  let d : I × Fin 4 → ℕ := fun p => (!z (locate a p)).toNat
  let di : I × Fin 4 → ℕ := fun p => if p.1 = i then d p else 0
  let dout : I × Fin 4 → ℕ := fun p => if p.1 = i then 0 else d p
  have hp (b : B) :
      di (e b).1 + di (e b).2 ≤
        jump (z (locate a (e b).1)) (z (locate a (e b).2)) +
          dout (e b).1 + dout (e b).2 := by
    have hn := hl b
    simp only [lower] at hn
    have hb (x y : Bool) : (!x).toNat ≤ jump x y + (!y).toNat := by
      cases x <;> cases y <;> decide
    have hjump (x y : Bool) : jump x y = jump y x := by
      cases x <;> cases y <;> rfl
    by_cases h1 : (e b).1.1 = i
    · by_cases h2 : (e b).2.1 = i
      · exact (hn (h1.trans h2.symm)).elim
      · simpa [di,dout,d,h1,h2,add_assoc] using
          hb (z (locate a (e b).1)) (z (locate a (e b).2))
    · by_cases h2 : (e b).2.1 = i
      · rw [hjump (z (locate a (e b).1)) (z (locate a (e b).2))]
        simpa [di,dout,d,h1,h2,add_assoc,add_comm] using
          hb (z (locate a (e b).2)) (z (locate a (e b).1))
      · simp [di,dout,h1,h2]
  have hdi : (∑ j, di (i,j)) ≤
      crossing e (fun _ => 1) (z ∘ locate a) +
        ∑ j, ∑ k, dout (j,k) := by
    have hi : (∑ j, ∑ k, di (j,k)) = ∑ j, di (i,j) := by
      rw [sum_eq_single i]
      · intro j _ hji
        simp [di,hji]
      · intro hi
        exact (hi (mem_univ i)).elim
    rw [← hi,hu di,hu dout,crossing]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro b _
    simpa [Function.comp_apply,add_assoc,add_left_comm,add_comm] using hp b
  have hother : (∑ j, ∑ k, dout (j,k)) ≤
      ∑ j ∈ univ.erase i,
        crossing (g j) (fun _ => 1) (fun v => z ⟨j,v⟩) := by
    have hz : (∑ k, dout (i,k)) = 0 := by simp [dout]
    have hsum := sum_erase_add univ (fun j => ∑ k, dout (j,k)) (mem_univ i)
    change (∑ j ∈ univ.erase i, ∑ k, dout (j,k)) + ∑ k, dout (i,k) =
      ∑ j, ∑ k, dout (j,k) at hsum
    rw [hz,add_zero] at hsum
    rw [← hsum]
    apply sum_le_sum
    intro j hj
    have hji : j ≠ i := ne_of_mem_erase hj
    have hpays := child_pays (hs j) (fun v => z ⟨j,v⟩) true (by
      simpa using hy j)
    simpa [dout,d,hji,locate] using hpays
  obtain ⟨v,hv⟩ := hv
  have hc := (hs i).cut (fun w => !z ⟨i,w⟩) ⟨v,by simp [hv]⟩
  rw [outlet] at hc
  have hports : (∑ j, ((!z ⟨i,a i j⟩).toNat)) = ∑ j, di (i,j) := by
    simp [di,d,locate]
  rw [hports] at hc
  have hcross : crossing (g i) (fun _ => 1) (fun v => !z ⟨i,v⟩) =
      crossing (g i) (fun _ => 1) (fun v => z ⟨i,v⟩) := by
    unfold crossing
    apply sum_congr rfl
    intro q _
    cases h1 : z ⟨i,(g i q).1⟩ <;> cases h2 : z ⟨i,(g i q).2⟩ <;>
      simp [h1,h2]
  rw [hcross] at hc
  have hfinal : 4 ≤ crossing (g i) (fun _ => 1) (fun v => z ⟨i,v⟩) +
      (∑ j ∈ univ.erase i, crossing (g j) (fun _ => 1) (fun v => z ⟨j,v⟩)) +
        crossing e (fun _ => 1) (z ∘ locate a) := by
    omega
  rw [joined_boundary]
  have hsum := sum_erase_add univ
    (fun j => crossing (g j) (fun _ => 1) (fun v => z ⟨j,v⟩)) (mem_univ i)
  change (∑ j ∈ univ.erase i, crossing (g j) (fun _ => 1) (fun v => z ⟨j,v⟩)) +
      crossing (g i) (fun _ => 1) (fun v => z ⟨i,v⟩) =
    ∑ j, crossing (g j) (fun _ => 1) (fun v => z ⟨j,v⟩) at hsum
  omega

/-- Closed substitution preserves subtour feasibility. -/
theorem closed_regular
    (hu : ∀ d : I × Fin 4 → ℕ,
      (∑ i, ∑ j, d (i,j)) = ∑ b, (d (e b).2 + d (e b).1))
    (hl : ∀ b, (lower e b).1 ≠ (lower e b).2)
    (h4 : ∀ z : I → Bool, PathSubtour.Nonconstant z →
      4 ≤ crossing (lower e) (fun _ => 1) z)
    (hs : ∀ i, RegularShore (g i) (a i)) :
    SubtourFeasible (graphPoint 4 (join g a e)) := by
  apply graphPoint_feasible 4 (by omega) (join g a e)
  · rintro (⟨i,d⟩|b)
    · intro h
      apply (hs i).loopless d
      simpa using (Sigma.mk.inj_iff.mp h).2
    · intro h
      exact hl b (congrArg Sigma.fst h)
  · intro q
    rw [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sigma]
    simp only [join,locate]
    change (∑ i, ∑ d, (q ⟨i,(g i d).1⟩ + q ⟨i,(g i d).2⟩)) +
        ∑ b, (q (locate a (e b).1) + q (locate a (e b).2)) =
      4 * ∑ i, ∑ v, q ⟨i,v⟩
    have hext : (∑ b, (q (locate a (e b).1) + q (locate a (e b).2))) =
        ∑ i, ∑ j, q (locate a (i,j)) := by
      calc
        _ = ∑ b, (q (locate a (e b).2) + q (locate a (e b).1)) := by
          apply sum_congr rfl
          intro b _
          omega
        _ = _ := (hu (fun p => q (locate a p))).symm
    rw [hext,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    exact regular_shore_sum (hs i) (fun v => q ⟨i,v⟩)
  · intro z hz
    let y : I → Bool := fun i => decide (∃ v, z ⟨i,v⟩ = true)
    by_cases hy : PathSubtour.Nonconstant y
    · exact (h4 y hy).trans (quotient_charge hu hs z y (by simp [y]))
    · have hy_eq : ∀ i j, y i = y j := by
        intro i j
        apply Decidable.byContradiction
        intro hne
        exact hy ⟨i,j,hne⟩
      have hall : ∀ i, ∃ v, z ⟨i,v⟩ = true := by
        obtain ⟨p,q,hpq⟩ := hz
        have ht : ∃ w, z w = true := by
          cases hp : z p <;> cases hq : z q
          · exact (hpq (hp.trans hq.symm)).elim
          · exact ⟨q,hq⟩
          · exact ⟨p,hp⟩
          · exact (hpq (hp.trans hq.symm)).elim
        obtain ⟨⟨i,v⟩,hv⟩ := ht
        intro j
        have hyj : y j = y i := hy_eq j i
        have hyi : y i = true := by
          simpa [y] using (show ∃ w, z ⟨i,w⟩ = true from ⟨v,hv⟩)
        have : y j = true := hyj.trans hyi
        simpa [y] using this
      obtain ⟨p,q,hpq⟩ := hz
      have hf : ∃ w, z w = false := by
        cases hp : z p <;> cases hq : z q
        · exact ⟨p,hp⟩
        · exact ⟨p,hp⟩
        · exact ⟨q,hq⟩
        · exact (hpq (hp.trans hq.symm)).elim
      obtain ⟨⟨i,v⟩,hv⟩ := hf
      exact one_child_charge hu hl hs z i hall ⟨v,hv⟩

#print axioms closed_regular

end
end CutParityLaw
