import SquarePorts

namespace RailBridge

open Finset

noncomputable section

variable {V B : Type} [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B]

omit [Fintype B] in
/-- Transport through paired orbits preserves the value at the two selected
non-paired ends. -/
theorem pair_transport
    (a : Equiv.Perm (V × Bool))
    (j : V × Bool → B × Bool) (i : B × Bool → V × Bool)
    (hj : ∀ p, j (twin p) = twin (j p))
    (hd : ∀ p, a (a p) = p → j (a p) = twin (j p))
    (hi : ∀ p, a (a (i p)) ≠ i p)
    (hji : ∀ p, j (i p) = p)
    (hij : ∀ p, a (a p) ≠ p → i (j p) = p)
    (x : V × Bool → Bool)
    (hx : ∀ p, a (a p) = p → x (a p) = x p)
    (p : B × Bool)
    (ht : ∀ q, (j q).1 = p.1 → x q = x (twin q)) :
    x (i p) = x (i (twin p)) := by
  classical
  let swap : Equiv.Perm (V × Bool) := {
    toFun := twin
    invFun := twin
    left_inv := twin_twin
    right_inv := twin_twin }
  let total (r : B × Bool) : ℕ :=
    ∑ q, if j q = r ∧ x q then 1 else 0
  let paired (r : B × Bool) : ℕ :=
    ∑ q, if j q = r ∧ a (a q) = q ∧ x q then 1 else 0
  have total_twin : total (twin p) = total p := by
    calc
      total (twin p) =
          ∑ q, if j q = twin p ∧ x q then 1 else 0 := rfl
      _ = ∑ q, if j (swap q) = twin p ∧ x (swap q) then 1 else 0 :=
        (Equiv.sum_comp swap _).symm
      _ = total p := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases hq : j q = p
        · have hfirst : (j q).1 = p.1 := congrArg Prod.fst hq
          have hxt := ht q hfirst
          simp [total, swap, hj, hq, hxt]
        · have hne : twin (j q) ≠ twin p := by
            intro h
            exact hq (by simpa using congrArg twin h)
          simp [total, swap, hj, hq, hne]
  have paired_twin : paired (twin p) = paired p := by
    calc
      paired (twin p) =
          ∑ q, if j q = twin p ∧ a (a q) = q ∧ x q then 1 else 0 := rfl
      _ = ∑ q, if j (a q) = twin p ∧ a (a (a q)) = a q ∧ x (a q)
          then 1 else 0 := (Equiv.sum_comp a _).symm
      _ = paired p := by
        apply Finset.sum_congr rfl
        intro q _
        have hcycle : a (a (a q)) = a q ↔ a (a q) = q := by
          constructor
          · exact fun h ↦ a.injective h
          · exact fun h ↦ congrArg a h
        by_cases hq : a (a q) = q
        · have hjq := hd q hq
          have hxq := hx q hq
          by_cases hjp : j q = p
          · simp [paired, hcycle, hq, hjq, hjp, hxq]
          · have hne : twin (j q) ≠ twin p := by
              intro h
              exact hjp (by simpa using congrArg twin h)
            simp [paired, hcycle, hq, hjq, hjp, hne]
        · simp [paired, hcycle, hq]
  have split (r : B × Bool) :
      total r = paired r + if x (i r) then 1 else 0 := by
    rw [show total r = ∑ q, if j q = r ∧ x q then 1 else 0 by rfl]
    rw [show paired r =
        ∑ q, if j q = r ∧ a (a q) = q ∧ x q then 1 else 0 by rfl]
    have hsingle : (∑ q, if q = i r ∧ x q then 1 else 0) =
        if x (i r) then 1 else 0 := by
      rw [Fintype.sum_eq_single (i r)]
      · simp
      · intro q hq
        simp [hq]
    rw [← hsingle]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    have hunique : j q = r ∧ a (a q) ≠ q ↔ q = i r := by
      constructor
      · rintro ⟨hjr, hq⟩
        exact (hij q hq).symm.trans (congrArg i hjr)
      · intro hq
        subst q
        exact ⟨hji r, hi r⟩
    by_cases hjr : j q = r
    · by_cases hq : a (a q) = q
      · have hne : q ≠ i r := by
          intro h
          exact hi r (h.symm ▸ hq)
        simp [hjr, hq, hne]
      · have heq : q = i r := hunique.mp ⟨hjr, hq⟩
        subst q
        simp [hji, hi]
    · have hne : q ≠ i r := by
        intro h
        exact hjr (h ▸ hji r)
      simp [hjr, hne]
  have hbits : (if x (i (twin p)) then 1 else 0) =
      if x (i p) then 1 else 0 := by
    have h₁ := split (twin p)
    have h₂ := split p
    omega
  cases h₁ : x (i p) <;> cases h₂ : x (i (twin p)) <;> simp_all

#print axioms pair_transport

end

end RailBridge
