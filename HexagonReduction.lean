import Hexagon

/-!
# Removal of redundant pairs of edges

Remove two copies of an edge if the graph stays connected. Each edge keeps its parity.
-/

namespace Hexagon

open Finset

/-- Each connected even multigraph contains a walk with equal or lower multiplicities. -/
theorem reduce_walk {V E : Type} [Fintype E] (w : Wiring V E) (n : E → ℕ)
    (hc : ∀ g : V → Bool, (∀ e, 0 < n e → g (w.ends e).1 = g (w.ends e).2) →
      ∀ v u, g v = g u)
    (he : ∀ v, Even (∑ i, n (w.edge v i))) :
    ∃ m : E → ℕ, Walk w m ∧ (∀ e, m e ≤ n e) ∧ ∀ e, (m e : ZMod 2) = (n e : ZMod 2) := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ m : E → ℕ, (∑ e, m e = k) ∧
      (∀ e, m e ≤ n e) ∧
      (∀ e, (m e : ZMod 2) = (n e : ZMod 2)) ∧
      (∀ g : V → Bool, (∀ e, 0 < m e → g (w.ends e).1 = g (w.ends e).2) → ∀ v u, g v = g u)
  have hex : ∃ k, P k := ⟨∑ e, n e, n, rfl, fun _ => le_rfl, fun _ => rfl, hc⟩
  obtain ⟨m, hsum, hle, hpar, hconn⟩ := Nat.find_spec hex
  have hno_drop : ∀ e, 2 ≤ m e →
      ¬ (∀ g : V → Bool,
          (∀ f, 0 < Function.update m e (m e - 2) f → g (w.ends f).1 = g (w.ends f).2) →
          ∀ v u, g v = g u) := by
    intro e he2 hconn'
    let m' : E → ℕ := Function.update m e (m e - 2)
    have hlt : ∑ f, m' f < ∑ f, m f := by
      apply Finset.sum_lt_sum
      · intro f _
        by_cases hfe : f = e
        · subst hfe
          simp [m']
        · simp [m', hfe]
      · refine ⟨e, mem_univ e, ?_⟩
        simp only [m', Function.update_self]
        omega
    have hle' : ∀ f, m' f ≤ n f := by
      intro f
      by_cases hfe : f = e
      · subst hfe
        simp only [m', Function.update_self]
        exact (Nat.sub_le _ _).trans (hle f)
      · simp [m', hfe, hle f]
    have hpar' : ∀ f, (m' f : ZMod 2) = (n f : ZMod 2) := by
      intro f
      by_cases hfe : f = e
      · subst hfe
        simp only [m', Function.update_self]
        rw [← hpar f]
        have hsub : m f - 2 + 2 = m f := by omega
        calc
          ((m f - 2 : ℕ) : ZMod 2)
              = ((m f - 2 : ℕ) : ZMod 2) + ((2 : ℕ) : ZMod 2) := by
                rw [ZMod.natCast_self, add_zero]
          _ = ((m f - 2 + 2 : ℕ) : ZMod 2) := by
                push_cast
                rfl
          _ = (m f : ZMod 2) := by rw [hsub]
      · simp [m', hfe, hpar f]
    exact Nat.find_min hex (hsum ▸ hlt) ⟨m', rfl, hle', hpar', hconn'⟩
  refine ⟨m, ⟨?_, hconn, ?_, ?_⟩, hle, hpar⟩
  · intro e
    by_contra hgt
    have he3 : 3 ≤ m e := by omega
    apply hno_drop e (by omega)
    intro g hg
    apply hconn g
    intro f hf
    apply hg f
    by_cases hfe : f = e
    · subst hfe
      simp only [Function.update_self]
      omega
    · simpa [Function.update_of_ne hfe] using hf
  · intro v
    have hsum_eq :
        ((∑ i, m (w.edge v i) : ℕ) : ZMod 2) = ((∑ i, n (w.edge v i) : ℕ) : ZMod 2) := by
      push_cast
      simp_rw [hpar]
    have hmod : (∑ i, m (w.edge v i)) % 2 = (∑ i, n (w.edge v i)) % 2 := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val hsum_eq
    rw [Nat.even_iff, hmod, ← Nat.even_iff]
    exact he v
  · intro e he2
    refine Classical.byContradiction fun hnb => ?_
    apply hno_drop e (by omega)
    intro g hg
    apply hconn g
    intro f hf
    have hother : ∀ q, q ≠ e → 0 < m q → g (w.ends q).1 = g (w.ends q).2 := by
      intro q hqe hq
      apply hg q
      simpa [Function.update_of_ne hqe] using hq
    by_cases hfe : f = e
    · subst hfe
      exact Classical.byContradiction fun hne => hnb ⟨g, hne, hother⟩
    · exact hother f hfe hf

#print axioms reduce_walk

end Hexagon
