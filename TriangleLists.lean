import StrictPacking
import WalkPeriods

/-!
# A strict triangle bound for all large list sizes

A cover of multiplicity k gives a list of 3k walks at four thirds.
One longer list with a total discount of 2k pays for all remainders modulo 3k.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture TSPRealTours

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {R : Equiv.Perm (I × Bool)} {x : V → V → ℝ} {k N : ℕ}

/-- A perfect matching selects one third of the rails. -/
theorem Matching.card {D : Finset I} (hD : Matching R D) :
    3 * D.card = Fintype.card I := by
  have he := hits_sum R D
  simp only [show ∀ p, Hits R D p = 1 from hD, sum_const,card_univ,
    Fintype.card_prod,Fintype.card_bool,smul_eq_mul,mul_one] at he
  omega

theorem Matching.event_bound {D : Finset I} (hD : Matching R D)
    {L : I → ℕ} (hL : ∀ i, 1 ≤ L i) :
    (∑ i ∈ D, L i) + 2 * D.card ≤ ∑ i, L i := by
  rw [← sum_add_sum_compl D L]
  apply Nat.add_le_add_left
  have hc : Dᶜ.card = 2 * D.card := by
    rw [card_compl, ← hD.card]
    omega
  simpa only [sum_const, smul_eq_mul, mul_one, hc] using
    (sum_le_sum (s := Dᶜ) fun i _ => hL i)

/-- The unmodified matching walks allow multiples of the base list length. -/
theorem Cover.walks {K : I → List V} {r : V}
    (h : Cover R k) (hcover : ∀ v, ∃ i, v ∈ K i) (hL : ∀ i, 2 ≤ (K i).length)
    (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (K i)) + portSum r K R c / 2)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) :
    WalkBudget x k := by
  obtain ⟨D,hD,hcount⟩ := h
  have hs (j) : HasSchedule R (fun i => (K i).length - 1) (D j) 1 0 := by
    refine ⟨fun _ _ => none, by simp, by simp, ?_⟩
    intro s f hc hr p q
    exact connected_except_port R hR h4 p f (fun i _ => hr i (by simp))
      (fun u _ _ => hc u) (.inl (hc p)) p q
  have h := strict_packing_of_cover hcover hL hx hv hR htri D hD hcount (by decide : 0 ≤ 1) hs
  rw [walk_budget_scale]
  simpa using h

/-- One strict list and the base list suffice for all larger sizes. -/
theorem WalkBudget.discount (hx : SubtourFeasible x)
    (hhalf : ∀ u v, x u v = 0 ∨ x u v = 1 / 2 ∨ x u v = 1)
    (hk : 0 < k) (hb : WalkBudget x k)
    {n : ℕ} (hs : WalkPacking x n (4 / 3 * n - 2 * k)) (m : ℕ) (hm : n ≤ m) :
    WalkPacking x m ((4 * m - 2) / 3) := by
  have hden (u v) : ∃ l : ℕ, (2 : ℝ) * x u v = l := by
    rcases hhalf u v with h|h|h
    · exact ⟨0,by simp [h]⟩
    · exact ⟨1,by norm_num [h]⟩
    exact ⟨2,by norm_num [h]⟩
  choose D hD using hden
  have ha (i) := walk_packing_diagonal hx (by decide : 0 < 2) (fun e => D e.1 e.2)
    (fun u v => by simpa using hD u v) i
  have hrepeat (b : ℕ) : WalkPacking x (b * (3 * k)) (b * (4 * (k : ℝ))) := by
    induction b with
    | zero => simpa using ha 0
    | succ b ih =>
      rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
      exact ih.add hb
  let a := (m-n) % (3*k)
  let b := (m-n) / (3*k)
  have hr : a + b * (3*k) = m-n := by
    rw [mul_comm b]
    exact Nat.mod_add_div _ _
  have hr' : n + b * (3*k) + a = m := by omega
  have h := (hs.add (hrepeat b)).add (ha a)
  rw [hr'] at h
  apply h.mono hx
  have hsmall : a + 1 ≤ 3*k := Nat.mod_lt _ (by positivity)
  have hlo : (a : ℝ) + 1 ≤ 3 * k := by exact_mod_cast hsmall
  have he : (n : ℝ) + b * (3 * (k : ℝ)) + a = m := by exact_mod_cast hr'
  push_cast
  linarith

/-- If each event occurs t times, the factor decreases by 2t/(3N). -/
theorem scheduled_tours (hn : 3 ≤ Fintype.card V) (r : V) (hk : 0 < k) (hN : 0 < N)
    {t : ℕ} (ht : t ≤ N)
    (hw : WalkPacking x (3 * k * N) (2 * ((2 * k * N - k * t : ℕ) : ℝ))) :
    ∃ l : Fin (3 * k * N) → List V, (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∀ u v z, c u z ≤ c u v + c v z) →
        (∑ j, pathCost c r (l j) r) / (3 * k * N) ≤
          (4 / 3 - 2 * t / (3 * N)) * objective c x := by
  obtain ⟨l,hl,hcost⟩ := hw.tours hn r
  refine ⟨l,hl,fun c hs hz htri => ?_⟩
  apply (div_le_iff₀ (by positivity)).mpr
  apply (hcost c hs hz htri).trans
  have hle : k * t ≤ 2 * k * N := by nlinarith
  rw [Nat.cast_sub hle]
  apply le_of_eq
  push_cast
  field_simp
  ring

#print axioms Cover.walks
#print axioms WalkBudget.discount
#print axioms scheduled_tours

end RailBridge.Subdivision
