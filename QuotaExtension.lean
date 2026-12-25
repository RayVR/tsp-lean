import QuotaContraction

/-!
# Two extensions of each row at the inserted triangle

The triangle joins all three labels. If the initial port has odd
incidence, one new label has even incidence in each extension.
The long edge is present if the opposite external count is even.
-/

namespace RailBridge.Subdivision.Insertion

open Finset Equiv LineCore

variable {I : Type} [Fintype I] [DecidableEq I] (r : I) (R : Perm (I × Bool))
    (f : I × Bool → ℕ) (b : Bool)

/-- The choice b selects a new label. The entries on the triangle are
in the order from the original label to the two new labels and back. -/
noncomputable def extendRow (q : (I ⊕ Bool) × Bool) : ℕ :=
  let t := portBit R f (r,false)
  match (ports r).symm q with
  | .inl (some p) => f p
  | .inl none => 1 - (if b then f (R.symm (r,false)) else f (r,false)) % 2
  | .inr i => ![if b then 1-t else 1,t,if b then 1 else 1-t] i

theorem extend_old (p : I × Bool) :
    extendRow r R f b (ports r (.inl (some p))) = f p := by
  simp [extendRow]

theorem extend_new :
    extendRow r R f b (ports r (.inl none)) =
      1 - (if b then f (R.symm (r,false)) else f (r,false)) % 2 := by
  simp [extendRow]

theorem extend_triangle (i : Fin 3) :
    extendRow r R f b (ports r (.inr i)) =
      let t := portBit R f (r,false)
      ![if b then 1-t else 1,t,if b then 1 else 1-t] i := by
  simp [extendRow]

theorem extend_bound {M : ℕ} (hm : 1 ≤ M) (hf : ∀ p, f p ≤ M)
    (q : (I ⊕ Bool) × Bool) : extendRow r R f b q ≤ M := by
  obtain ⟨o,rfl⟩ := (ports r).surjective q
  rcases o with (_|p)|i
  · rw [extend_new]
    omega
  · rw [extend_old]
    exact hf p
  rw [extend_triangle]
  fin_cases i <;> cases b <;> simp [portBit] <;> omega

theorem extend_kept (p : I × Bool) (hp : p ≠ (r,false)) :
    portBit (rotation r R) (extendRow r R f b) (.inl p.1,p.2) = portBit R f p := by
  rw [kept_bit r _ _ hp]
  simp only [extend_old]

theorem extend_root :
    portBit (rotation r R) (extendRow r R f b) (.inl r,false) = portBit R f (r,false) := by
  have ht := triangle_bit (R := R) r (extendRow r R f b) 2
  rw [extend_triangle,extend_triangle] at ht
  change portBit (rotation r R) (extendRow r R f b) (.inl r,false) =
    ((if b then 1-portBit R f (r,false) else 1) +
      (if b then 1 else 1-portBit R f (r,false))) % 2 at ht
  rw [ht]
  cases b <;> simp [portBit] <;> omega

theorem extend_first (a : Bool) :
    portBit (rotation r R) (extendRow r R f b) (.inr a,false) =
      if b = a then 1-portBit R f (r,false) else 1 := by
  have hu : (rotation r R).symm (ports r (.inl none)) =
      ports r (.inl (some (R.symm (r,false)))) := by
    rw [Equiv.symm_apply_eq,long_step,Equiv.apply_symm_apply,if_pos rfl]
  have hv : (rotation r R).symm (ports r (.inl (some (r,false)))) =
      ports r (.inl none) := by rw [Equiv.symm_apply_eq,new_step]
  cases a
  · change portBit _ _ (ports r (.inl none)) = _
    rw [portBit,hu,extend_new,extend_old]
    cases b <;> simp [portBit] <;> omega
  have he : ((Sum.inr true : I ⊕ Bool),false) = ports r (.inl (some (r,false))) := by
    simp [ports]
  rw [he,portBit,hv,extend_old,extend_new]
  cases b <;> simp [portBit] <;> omega

theorem extend_second (a : Bool) :
    portBit (rotation r R) (extendRow r R f b) (.inr a,true) =
      if b = a then 1-portBit R f (r,false) else 1 := by
  cases a
  · have ht := triangle_bit (R := R) r (extendRow r R f b) 0
    rw [extend_triangle,extend_triangle] at ht
    change portBit (rotation r R) (extendRow r R f b) (.inr false,true) = (portBit R f (r,false) +
      (if b then 1-portBit R f (r,false) else 1)) % 2 at ht
    rw [ht]
    cases b <;> simp [portBit] <;> omega
  have ht := triangle_bit (R := R) r (extendRow r R f b) 1
  rw [extend_triangle,extend_triangle] at ht
  change portBit (rotation r R) (extendRow r R f b) (.inr true,true) =
    ((if b then 1 else 1-portBit R f (r,false)) + portBit R f (r,false)) % 2 at ht
  rw [ht]
  cases b <;> simp [portBit] <;> omega

theorem extend_original (i : I) :
    portBit (rotation r R) (extendRow r R f b) (.inl i,false) = portBit R f (i,false) := by
  by_cases h : i = r
  · subst i
    exact extend_root r R f b
  exact extend_kept r R f b (i,false) (by simp [h])

theorem extend_even (hR : ∀ p, p.1 ≠ (R p).1)
    (he : ∀ i, Even (∑ e ∈ incident R i, f e)) (i : I ⊕ Bool) :
    Even (∑ q ∈ incident (rotation r R) i, extendRow r R f b q) := by
  rw [even_iff_bits (loopless r hR)]
  cases i with
  | inl i =>
    rw [extend_original, (even_iff_bits hR f i).mp (he i)]
    exact (extend_kept r R f b (i,true) (by simp)).symm
  | inr a => rw [extend_first,extend_second]

/-- The triangle edges with positive count connect the new labels
to the original one. Two edges suffice in every case. -/
private theorem joined_triangle (z : I ⊕ Bool → Bool)
    (hz : ∀ q, 0 < extendRow r R f b q → z q.1 = z (rotation r R q).1) :
    z (.inl r) = z (.inr false) ∧ z (.inl r) = z (.inr true) := by
  have h (i : Fin 3) := hz (ports r (.inr i))
  simp only [triangle_step,extend_triangle] at h
  have h₀ : 0 < (if b then 1-portBit R f (r,false) else 1) →
      z (.inl r) = z (.inr false) := h 0
  have h₁ : 0 < portBit R f (r,false) → z (.inr false) = z (.inr true) := h 1
  have h₂ : 0 < (if b then 1 else 1-portBit R f (r,false)) →
      z (.inr true) = z (.inl r) := h 2
  by_cases hu : 0 < portBit R f (r,false)
  · cases b
    · exact ⟨h₀ (by simp), (h₀ (by simp)).trans (h₁ hu)⟩
    exact ⟨((h₁ hu).trans (h₂ (by simp))).symm,(h₂ (by simp)).symm⟩
  exact ⟨h₀ (by split <;> omega),(h₂ (by split <;> omega)).symm⟩

theorem extend_connected
    (hc : Connected (fun p => (p.1,(R p).1)) (univ.filter fun p => 0 < f p)) :
    Connected (fun p => (p.1,(rotation r R p).1))
      (univ.filter fun p => 0 < extendRow r R f b p) := by
  intro z hz
  have hz' (q) (hq : 0 < extendRow r R f b q) : z q.1 = z (rotation r R q).1 :=
    hz q (mem_filter.mpr ⟨mem_univ _,hq⟩)
  obtain ⟨hu,hv⟩ := joined_triangle r R f b z hz'
  have he (i : I ⊕ Bool) : z i = z (.inl (fold r i)) := by
    rcases i with i|(_|_)
    · rfl
    · exact hu.symm
    exact hv.symm
  have ht : ∀ i j : I, z (.inl i) = z (.inl j) := by
    apply hc (fun i => z (.inl i))
    intro p hp
    have h := hz' (ports r (.inl (some p))) (by rw [extend_old]; exact (mem_filter.mp hp).2)
    rw [old_label,next_label] at h
    have hx : z (if p = (r,false) then Sum.inr true else Sum.inl p.1) = z (.inl p.1) := by
      split
      · rename_i heq
        rw [heq]
        exact hv.symm
      rfl
    have hy : z (if R p = (r,false) then Sum.inr false else Sum.inl (R p).1) =
        z (.inl (R p).1) := by
      split
      · rename_i heq
        rw [heq]
        exact hu.symm
      rfl
    exact hx.symm.trans (h.trans hy)
  intro i j
  exact (he i).trans ((ht _ _).trans (he j).symm)

#print axioms extend_connected
#print axioms extend_even

end RailBridge.Subdivision.Insertion
