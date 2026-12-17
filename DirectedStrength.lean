import ConditionalFlux
import DirectedSymmetry

/-!
The two conditional vectors add to six copies of the arc set.
Thus the local cut certificates also imply a two-arc lower bound for each directed cut.
-/

namespace DirectedGap

variable {V E : Type} [Fintype E]

/-- Zero flux gives the same number of arcs in each direction. -/
theorem out_count (g : E → V × V) (x : V → Bool)
    (hz : flux g (fun _ => 1) x = 0) :
    (variation g (fun _ => 1) x : ℝ) =
      2 * ∑ e, if x (g e).1 = true ∧ x (g e).2 = false then (1:ℝ) else 0 := by
  have h : (variation g (fun _ => 1) x : ℤ) + flux g (fun _ => 1) x =
      2 * ∑ e, if x (g e).1 = true ∧ x (g e).2 = false then (1:ℤ) else 0 := by
    unfold variation flux
    rw [Nat.cast_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by cases x (g e).1 <;> cases x (g e).2 <;> norm_num
  rw [hz, add_zero] at h
  exact_mod_cast h

theorem unit_flux {r : ℕ} [NeZero r] (hr : 6 ≤ r) (k : ℕ) (x : Vertex r k → Bool) :
    flux (network r k) (fun _ => 1) x = 0 := by
  let e : Arc r k := .inl (false,0)
  have h :
      (6:ℤ) * flux (network r k) (fun _ => 1) x =
      flux (network r k) (fun f => cap false (moment r k e f)) x +
      flux (network r k) (fun f => cap true (moment r k e f)) x := by
    unfold flux
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← add_mul, ← mul_assoc]
    simp [cap, Nat.cast_sub (moment_bounds r k e f).2]
  rw [moment_flux hr, moment_flux hr] at h
  omega

theorem unit_variation {r : ℕ} [NeZero r] (k : ℕ) (e : Arc r k)
    (x : Vertex r k → Bool)
    (h : ∀ neg, 2 * quota neg ≤
      variation (network r k) (fun f => cap neg (moment r k e f)) x) :
    4 ≤ variation (network r k) (fun _ => 1) x := by
  have he :
      6 * variation (network r k) (fun _ => 1) x =
      variation (network r k) (fun f => cap false (moment r k e f)) x +
      variation (network r k) (fun f => cap true (moment r k e f)) x := by
    unfold variation
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hb := (moment_bounds r k e f).2
    simp only [cap,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> omega
  have hp := h false
  have hn := h true
  simp [quota] at hp hn
  omega

/-- Each vertex is the tail of an arc if each directional cut is nonempty. -/
theorem tail_surjective [Nontrivial V] {g : E → V × V} {D : ℕ} (hD : 1 ≤ D)
    (hc : ∀ x : V → Bool, (∃ u v, x u ≠ x v) →
      (D:ℝ) ≤ ∑ e, if x (g e).1 = true ∧ x (g e).2 = false then (1:ℝ) else 0) :
    Function.Surjective (fun e => (g e).1) := by
  classical
  intro u
  obtain ⟨v,hv⟩ := exists_ne u
  have h := hc (fun a => decide (a = u)) ⟨u,v,by simp [hv]⟩
  by_contra hn
  push_neg at hn
  simp [hn] at h
  omega

#print axioms out_count
#print axioms unit_flux
#print axioms unit_variation
#print axioms tail_surjective

end DirectedGap
