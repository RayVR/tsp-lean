import PetersenTours
import OrientHall
import DirectedStrength

/-!
# Petersen complements

In the Petersen expansion, the three complements cannot all be connected and even.
-/

namespace Petersen

open Finset FractionalCuts RailBridge.Subdivision
open DirectedGap EvenComplements

noncomputable section

private def routeCount {E : Type} [Fintype E] {n : ℕ}
    (P : E → Steps Edge n) (i : Edge) (t : Fin n) : ℕ :=
  ∑ e, (P e i t).val

private theorem closed_route_sum {E : Type} [Fintype E] [Nonempty E]
    {n : ℕ} (g : E → RailBridge.Subdivision.City Edge n ×
      RailBridge.Subdivision.City Edge n)
    (P : E → Steps Edge n)
    (hp : ∀ e, Route rotor (g e).1 (g e).2 (P e))
    (hspan : Spanning g (fun _ ↦ 1)) (r : RailBridge.Subdivision.City Edge n) :
    Route rotor r r (fun i t ↦ ∑ e, P e i t) := by
  obtain ⟨τ, hτ, -⟩ := directed_euler g hspan
  constructor
  · intro i s t
    rw [← sum_add_distrib]
    simp_rw [(hp _).1]
    rw [sum_add_distrib]
    have htarget : (∑ e, band i s t (g e).2) = ∑ e, band i s t (g e).1 := by
      calc
        (∑ e, band i s t (g e).2) = ∑ e, band i s t (g (τ e)).1 := by
          apply sum_congr rfl
          intro e _
          rw [hτ e]
        _ = ∑ e, band i s t (g e).1 := by
          simpa using Equiv.sum_comp τ (fun e ↦ band i s t (g e).1)
    rw [htarget, twice]
    exact (twice _).symm
  · intro s z hz
    simp only [sum_mul]
    rw [sum_comm]
    simp only [(hp _).2 s z hz, sum_add_distrib]
    have htarget : (∑ e, z (endOf s (g e).2)) = ∑ e, z (endOf s (g e).1) := by
      calc
        (∑ e, z (endOf s (g e).2)) = ∑ e, z (endOf s (g (τ e)).1) := by
          apply sum_congr rfl
          intro e _
          rw [hτ e]
        _ = ∑ e, z (endOf s (g e).1) := by
          simpa using Equiv.sum_comp τ (fun e ↦ z (endOf s (g e).1))
    rw [htarget, twice]
    exact (twice _).symm

private theorem rail_cuts_of_spanning_routes {E : Type}
    [Fintype E] [DecidableEq E] [Nonempty E] {n : ℕ}
    (g : E → RailBridge.Subdivision.City Edge n ×
      RailBridge.Subdivision.City Edge n)
    (P : E → Steps Edge n)
    (hp : ∀ e, Route rotor (g e).1 (g e).2 (P e))
    (hspan : Spanning g (fun _ ↦ 1)) :
    RailCuts rotor (routeCount P) := by
  have hclosed (r : RailBridge.Subdivision.City Edge n) :=
    closed_route_sum g P hp hspan r
  constructor
  · intro i s t hst
    have hparity := (hclosed (i, 0)).1 i s t
    rw [twice] at hparity
    have hmod : (routeCount P i s + routeCount P i t) % 2 = 0 := by
      have hz : ((routeCount P i s + routeCount P i t : ℕ) : ZMod 2) = 0 := by
        unfold routeCount
        simpa only [Nat.cast_add, Nat.cast_sum, ZMod.natCast_zmod_val] using hparity
      exact Nat.mod_eq_zero_of_dvd
        ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    let f : RailBridge.Subdivision.City Edge n → Bool :=
      fun x ↦ decide (band i s t x = 1)
    have hf : ∃ u v, f u ≠ f v := by
      rcases lt_or_gt_of_ne hst with hst | hst
      · refine ⟨(i, s.succ), (i, 0), ?_⟩
        simp [f, band, hst, show ¬ t.val < s.val + 1 by omega]
      · refine ⟨(i, t.succ), (i, 0), ?_⟩
        simp [f, band, hst, show ¬ s.val < t.val + 1 by omega]
    have htwo := hspan.2 f hf
    have hterm (e : E) :
        (if f (g e).1 ≠ f (g e).2 then 1 else 0) ≤
          (P e i s).val + (P e i t).val := by
      by_cases hcross : f (g e).1 ≠ f (g e).2
      · have hband : band i s t (g e).1 + band i s t (g e).2 = 1 := by
          unfold f at hcross
          generalize band i s t (g e).1 = a at hcross ⊢
          generalize band i s t (g e).2 = b at hcross ⊢
          fin_cases a <;> fin_cases b <;> simp_all
        have hroute := (hp e).1 i s t
        rw [hband] at hroute
        have hval := congrArg ZMod.val hroute
        simp only [ZMod.val_one, ZMod.val_add] at hval
        rw [if_pos hcross]
        omega
      · simp [hcross]
    have hlower : 2 ≤ routeCount P i s + routeCount P i t := by
      calc
        2 ≤ variation g (fun _ ↦ 1) f := htwo
        _ ≤ routeCount P i s + routeCount P i t := by
          unfold variation routeCount
          simp only [one_mul]
          rw [← sum_add_distrib]
          exact sum_le_sum fun e _ ↦ hterm e
    exact ⟨hlower, hmod⟩
  · intro p t
    have h := closed_at_vertex rotor_three (hclosed (p.1, 0)) t p
    have hz : ((routeCount P p.1 t + routeCount P (rotor p).1 t +
        routeCount P (rotor (rotor p)).1 t : ℕ) : ZMod 2) = 0 := by
      unfold routeCount
      simpa only [Nat.cast_add, Nat.cast_sum, ZMod.natCast_zmod_val,
        ← sum_add_distrib] using h
    exact Nat.mod_eq_zero_of_dvd
      ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hz)

theorem no_even_routed_complements {E : Type}
    [Fintype E] [DecidableEq E] [Nonempty E] {n : ℕ}
    (hn : 4 ≤ n) (ends : E → RailBridge.Subdivision.City Edge n ×
      RailBridge.Subdivision.City Edge n)
    (P : E → Steps Edge n) (hp : ∀ e, Route rotor (ends e).1 (ends e).2 (P e))
    (hload : ∀ i t, routeCount P i t ≤ 2)
    (color : E → Fin 3)
    (hne : ∀ i, Nonempty (Complement color i))
    (hloop : ∀ i (e : Complement color i), (ends e.1).1 ≠ (ends e.1).2)
    (heven : ∀ i v, Even
      (univ.filter fun e : Complement color i ↦
        Incident (fun q : Complement color i ↦ ends q.1) e v).card)
    (hconnected : ∀ i (f : RailBridge.Subdivision.City Edge n → Bool),
      (∃ u v, f u ≠ f v) →
      ∃ e : Complement color i, f (ends e.1).1 ≠ f (ends e.1).2) : False := by
  let a : Fin 3 → Edge → Fin n → ℕ := fun i q t ↦
    ∑ e : Complement color i, (P e.1 q t).val
  have ha (i : Fin 3) : RailCuts rotor (a i) := by
    letI : Nonempty (Complement color i) := hne i
    obtain ⟨orient, horient, hspan⟩ := spanning_orientation_of_even_degrees
      (fun e : Complement color i ↦ ends e.1) (hloop i) (heven i) (hconnected i)
    have hr (e : Complement color i) :
        Route rotor (orient e).1 (orient e).2 (P e.1) := by
      rcases horient e with h | h
      · simpa [h] using hp e.1
      · simpa [h] using (hp e.1).symm
    exact rail_cuts_of_spanning_routes orient (fun e ↦ P e.1) hr hspan
  have hb (q : Edge) (t : Fin n) : ∑ i, a i q t ≤ 4 := by
    have hdouble : (∑ i, a i q t) = 2 * routeCount P q t := by
      simpa only [two_nsmul, two_mul, a, routeCount] using
        sum_complements color (fun e => (P e q t).val)
    rw [hdouble]
    exact Nat.mul_le_mul_left 2 (hload q t)
  obtain ⟨i, t, hbad⟩ := no_odd_walks (k := 1) (by decide) (by omega) a ha
  exact (not_lt_of_ge (hb i t)) hbad

abbrev CanonicalEdge (n : ℕ) := ((Edge × Fin n) × Bool) ⊕ Port

def canonicalEnds {n : ℕ} : CanonicalEdge n →
    RailBridge.Subdivision.City Edge n × RailBridge.Subdivision.City Edge n
  | .inl ((i, t), _) => ((i, t.castSucc), (i, t.succ))
  | .inr p => (tip n p, tip n (rotor p))

def canonicalRoute {n : ℕ} : CanonicalEdge n → Steps Edge n
  | .inl ((i, t), _) => oneStep i t
  | .inr _ => 0

theorem no_even_canonical_complements {n : ℕ} (hn : 4 ≤ n)
    (color : CanonicalEdge n → Fin 3)
    (hne : ∀ i, Nonempty (Complement color i))
    (heven : ∀ i v, Even
      (univ.filter fun e : Complement color i ↦
        Incident (fun q : Complement color i ↦ canonicalEnds q.1) e v).card)
    (hconnected : ∀ i (f : RailBridge.Subdivision.City Edge n → Bool),
      (∃ u v, f u ≠ f v) →
      ∃ e : Complement color i,
        f (canonicalEnds e.1).1 ≠ f (canonicalEnds e.1).2) : False := by
  have hp (e : CanonicalEdge n) : Route rotor (canonicalEnds e).1
      (canonicalEnds e).2 (canonicalRoute e) := by
    rcases e with ⟨⟨i, t⟩, b⟩ | p
    · exact route_step rotor i t
    · exact route_cap rotor p
  have hload (i : Edge) (t : Fin n) : routeCount canonicalRoute i t ≤ 2 := by
    unfold routeCount canonicalRoute oneStep
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
      Pi.zero_apply, ZMod.val_zero, add_zero]
    have hv (q : Edge) (s : Fin n) :
        (if i = q ∧ t = s then (1 : ZMod 2) else 0).val =
          if i = q ∧ t = s then 1 else 0 := by
      by_cases h : i = q ∧ t = s
      · simp only [if_pos h, ZMod.val_one]
      · simp only [if_neg h, ZMod.val_zero]
    simp_rw [hv]
    rw [Fintype.sum_eq_single i]
    · rw [Fintype.sum_eq_single t]
      · simp
      · intro s hst
        simp [Ne.symm hst]
    · intro q hq
      have hiq : i ≠ q := fun h ↦ hq h.symm
      simp [hiq]
  have hloop (i : Fin 3) (e : Complement color i) :
      (canonicalEnds e.1).1 ≠ (canonicalEnds e.1).2 := by
    rcases e.1 with ⟨⟨q, t⟩, b⟩ | p
    · intro h
      have := congrArg (fun x => x.2.val) h
      simp [canonicalEnds] at this
    · intro h
      have hfst := congrArg Prod.fst h
      change p.1 = (rotor p).1 at hfst
      exact rotor_ne p hfst
  exact no_even_routed_complements hn canonicalEnds canonicalRoute hp hload color hne
    hloop heven hconnected

#print axioms no_even_routed_complements
#print axioms no_even_canonical_complements

end
end Petersen
