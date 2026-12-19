import StrictPacking

/-!
# Balanced local changes

Each local change has the same frequency for each rail.
Different rails in one row can have different changes.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V]
  {R : Equiv.Perm (I × Bool)} {K : I → List V} {r : V}
  {x : V → V → ℝ} {n k t : ℕ}

private def localEvent (L : I → ℕ) (i : I) : Fin (L i) ⊕ Bool → StrictEvent L
  | .inl s => .split i s
  | .inr b => .detach (i, b)

omit [Fintype I] [DecidableEq I] in
private theorem localEvent_injective (L : I → ℕ) (i : I) :
    Function.Injective (localEvent L i) := by
  intro a b h
  cases a <;> cases b <;> simp [localEvent] at h ⊢
  · exact h
  · exact h

omit [Fintype I] in
private theorem exists_balanced_event_assignment
    (L : I → ℕ) (hL : ∀ i, L i = n)
    (D : Fin (3 * k) → Finset I)
    (hcount : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (hkt : k = t * (n + 2)) :
    ∃ σ : Fin (3 * k) → I → Option (StrictEvent L),
      (∀ j i z, σ j i = some z → z.edge ∈ D j) ∧
      (∀ z : StrictEvent L,
        (univ.filter fun j => σ j z.edge = some z).card = t) := by
  classical
  let Occ := fun i : I => {j : Fin (3 * k) // i ∈ D j}
  let Q := fun i : I => Fin t × (Fin (L i) ⊕ Bool)
  have hcard (i : I) : Fintype.card (Occ i) = Fintype.card (Q i) := by
    simp only [Occ, Q, Fintype.card_subtype, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_sum, Fintype.card_bool]
    rw [hcount i, hL i, hkt]
  let e : ∀ i, Occ i ≃ Q i := fun i => Fintype.equivOfCardEq (hcard i)
  let σ : Fin (3 * k) → I → Option (StrictEvent L) := fun j i =>
    if h : i ∈ D j then some (localEvent L i (e i ⟨j, h⟩).2) else none
  refine ⟨σ, ?_, ?_⟩
  · intro j i z hz
    unfold σ at hz
    split at hz
    next h =>
      have he : z = localEvent L i (e i ⟨j, h⟩).2 := Option.some.inj hz.symm
      subst z
      cases (e i ⟨j, h⟩).2 <;> simpa [localEvent, StrictEvent.edge] using h
    next => contradiction
  · intro z
    let i := z.edge
    have hz : ∃ q : Fin (L i) ⊕ Bool, localEvent L i q = z := by
      cases z with
      | split u s => exact ⟨.inl s, rfl⟩
      | detach p => exact ⟨.inr p.2, rfl⟩
    obtain ⟨q, hq⟩ := hz
    let F : Fin (3 * k) → ℕ := fun j =>
      if σ j i = some z then 1 else 0
    let G : Occ i → ℕ := fun u => if (e i u).2 = q then 1 else 0
    have hrestrict : (∑ j, F j) = ∑ u : Occ i, G u := by
      calc
        (∑ j, F j) = ∑ j ∈ univ.filter (fun j => i ∈ D j), F j := by
          symm
          apply sum_subset (filter_subset _ _)
          intro j _ hj
          have hjD : i ∉ D j := by simpa using hj
          simp [F, σ, hjD]
        _ = ∑ u : Occ i, F u.1 :=
          sum_subtype (univ.filter fun j => i ∈ D j) (by simp) F
        _ = ∑ u : Occ i, G u := by
          apply sum_congr rfl
          intro u _
          have huD : i ∈ D u.1 := u.2
          simp only [F, G, σ, huD, if_pos, Option.some.injEq]
          rw [← hq]
          by_cases h : (e i u).2 = q
          · simp [h]
          · have hh : localEvent L i (e i u).2 ≠ localEvent L i q :=
              fun he => h (localEvent_injective L i he)
            simp [h, hh]
    calc
      (univ.filter fun j => σ j z.edge = some z).card = ∑ j, F j := by
        rw [card_filter]
      _ = ∑ u : Occ i, G u := hrestrict
      _ = ∑ u : Q i, if u.2 = q then 1 else 0 :=
        e i |>.sum_comp (fun u => if u.2 = q then 1 else 0)
      _ = t := by
        rw [Fintype.sum_prod_type]
        simp [Q]

omit [Fintype I] in
private theorem balanced_step_sum
    (L : I → ℕ) (D : Fin (3 * k) → Finset I)
    (σ : Fin (3 * k) → I → Option (StrictEvent L))
    (hvalid : ∀ j i z, σ j i = some z → z.edge ∈ D j)
    (hone : ∀ z : StrictEvent L,
      (univ.filter fun j => σ j z.edge = some z).card = t)
    (hcount : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (i : I) (s : Fin (L i)) :
    (∑ j, scheduledStep (D j) (σ j i) i s) = 4 * k - 2 * t := by
  have hsub : (univ.filter fun j => σ j i = some (.split i s)) ⊆
      univ.filter fun j => i ∈ D j := by
    intro j hj
    have he := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _, hvalid j i (.split i s) he⟩
  have hcard := card_sdiff hsub
  have hall := filter_card_add_filter_neg_card_eq_card
    (s := univ) (fun j : Fin (3 * k) => i ∈ D j)
  have hone' := hone (.split i s)
  simp only [StrictEvent.edge] at hone'
  have htk : t ≤ k := by
    calc
      t = (univ.filter fun j => σ j i = some (.split i s)).card := hone'.symm
      _ ≤ (univ.filter fun j => i ∈ D j).card := card_le_card hsub
      _ = k := hcount i
  rw [hone', hcount i] at hcard
  rw [hcount i, card_univ, Fintype.card_fin] at hall
  unfold scheduledStep
  rw [sum_ite]
  simp only [sum_const, smul_eq_mul, mul_one]
  have heq : (univ.filter fun j => i ∈ D j).filter
      (fun j => σ j i ≠ some (.split i s)) =
      (univ.filter fun j => i ∈ D j) \
        (univ.filter fun j => σ j i = some (.split i s)) := by
    ext j
    simp
  rw [sum_ite, heq, sum_const_zero, zero_add, sum_const, smul_eq_mul]
  omega

omit [Fintype I] in
private theorem cap_indicator
    (L : I → ℕ) (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (D : Finset I) (hD : Matching R D)
    (σ : I → Option (StrictEvent L))
    (hv : ∀ i z, σ i = some z → z.edge ∈ D) (p : I × Bool) :
    multiCap R D σ p =
      (if p.1 ∈ D then if σ p.1 = some (.detach p) then 0 else 1 else 0) +
      (if (R p).1 ∈ D then if σ (R p).1 = some (.detach (R p)) then 0 else 1 else 0) +
      (if (R (R p)).1 ∈ D then
        if σ (R (R p)).1 = some (.detach (R (R p))) then 1 else 0 else 0) := by
  have hm := hD p
  simp only [Hits] at hm
  unfold multiCap
  rw [scheduledCap_eq hR htri hD (σ (matchedPort R D p).1)
    (fun z hz => hv (matchedPort R D p).1 z hz) p]
  by_cases h0 : p.1 ∈ D <;> by_cases h1 : (R p).1 ∈ D <;>
    by_cases h2 : (R (R p)).1 ∈ D
  all_goals simp [matchedPort, matchingCap, h0, h1, h2] at hm ⊢

omit [Fintype I] in
private theorem balanced_cap_sum
    (L : I → ℕ) (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (D : Fin (3 * k) → Finset I) (hD : ∀ j, Matching R (D j))
    (σ : Fin (3 * k) → I → Option (StrictEvent L))
    (hvalid : ∀ j i z, σ j i = some z → z.edge ∈ D j)
    (hone : ∀ z : StrictEvent L,
      (univ.filter fun j => σ j z.edge = some z).card = t)
    (hcount : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (p : I × Bool) :
    (∑ j, multiCap R (D j) (σ j) p) = 2 * k - t := by
  simp_rw [cap_indicator L hR htri (D _) (hD _) (σ _) (hvalid _) p,
    sum_add_distrib]
  have part (q : I × Bool) :
      (∑ j, if q.1 ∈ D j then if σ j q.1 = some (.detach q) then 0 else 1 else 0) =
        k - t := by
    rw [sum_ite]
    have hsub : (univ.filter fun j => σ j q.1 = some (.detach q)) ⊆
        univ.filter fun j => q.1 ∈ D j := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, hvalid j q.1 (.detach q) (mem_filter.mp hj).2⟩
    have he : (univ.filter fun j => q.1 ∈ D j).filter
        (fun j => σ j q.1 ≠ some (.detach q)) =
        (univ.filter fun j => q.1 ∈ D j) \
          (univ.filter fun j => σ j q.1 = some (.detach q)) := by
      ext j
      simp
    rw [sum_ite, he, sum_const_zero, zero_add, sum_const, smul_eq_mul,
      card_sdiff hsub, hcount q.1]
    have hz := hone (.detach q)
    simp only [StrictEvent.edge] at hz
    rw [hz]
    simp
  have last (q : I × Bool) :
      (∑ j, if q.1 ∈ D j then if σ j q.1 = some (.detach q) then 1 else 0 else 0) =
        t := by
    calc
      _ = ∑ j, if σ j q.1 = some (.detach q) then 1 else 0 := by
        apply sum_congr rfl
        intro j _
        by_cases he : σ j q.1 = some (.detach q)
        · have hDq := hvalid j q.1 (.detach q) he
          have hDq' : q.1 ∈ D j := by simpa [StrictEvent.edge] using hDq
          simp [he, hDq']
        · simp [he]
      _ = (univ.filter fun j => σ j q.1 = some (.detach q)).card := by
        rw [card_filter]
      _ = t := by
        have hz := hone (.detach q)
        simpa only [StrictEvent.edge] using hz
  rw [part p, part (R p), last (R (R p))]
  have ht : t ≤ k := by
    have hz := hone (.detach p)
    simp only [StrictEvent.edge] at hz
    calc
      t = (univ.filter fun j => σ j p.1 = some (.detach p)).card := hz.symm
      _ ≤ (univ.filter fun j => p.1 ∈ D j).card := by
        apply card_le_card
        intro j hj
        exact mem_filter.mpr
          ⟨mem_univ _, hvalid j p.1 (.detach p) (mem_filter.mp hj).2⟩
      _ = k := hcount p.1
  omega

/-- Each complete block decreases the total load by two units. -/
theorem triangle_balanced_schedule
    (hn : 0 < n) (hkt : k = t * (n + 2))
    (hcover : ∀ v, ∃ i, v ∈ K i)
    (hK : ∀ i, (K i).length = n + 1)
    (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (K i)) + portSum r K R c / 2)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (D : Fin (3 * k) → Finset I) (hD : ∀ j, Matching R (D j))
    (hcount : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (hconn : ∀ j (f : I × Bool → Bool),
      (∀ p, f p = f (R p)) →
      (∀ i, i ∉ D j → f (i, false) = f (i, true)) → ∀ p q, f p = f q) :
    WalkPacking x (3 * k) (4 * (k : ℝ) - 2 * t) := by
  classical
  let L : I → ℕ := fun i => (K i).length - 1
  have hL (i : I) : L i = n := by
    simp only [L, hK i]
    omega
  obtain ⟨σ, hvalid, hone⟩ :=
    exists_balanced_event_assignment L hL D hcount hkt
  let a : Fin (3 * k) → I → ℕ := fun j => multiBase (D j) (σ j)
  let b : Fin (3 * k) → I × Bool → ℕ := fun j => multiCap R (D j) (σ j)
  let d : Fin (3 * k) → RailEdge K → ℕ := fun j e =>
    scheduledStep (D j) (σ j e.1) e.1 e.2
  have htwo : t ≤ 2 * k := by
    rw [hkt]
    nlinarith
  have hp : WalkPacking x (3 * k) (2 * ((2 * k - t : ℕ) : ℝ)) := by
    apply walk_budget_of_steps hcover (fun i => by rw [hK i]; omega) hx hv a b d
    · intro e
      change (∑ j, scheduledStep (D j) (σ j e.1) e.1 e.2) ≤ 2 * (2 * k - t)
      rw [balanced_step_sum L D σ hvalid hone hcount]
      omega
    · intro p
      change (∑ j, multiCap R (D j) (σ j) p) ≤ 2 * k - t
      rw [balanced_cap_sum L hR htri D hD σ hvalid hone hcount]
    · intro j p
      exact multi_event_even hR htri (D j) (hD j) (σ j) (hvalid j) p
    · intro j e
      exact scheduledStep_parity (σ j e.1) (hvalid j e.1) e.1 e.2
    · intro j e
      exact scheduledStep_pos (σ j e.1) (hvalid j e.1) e.1 e.2
    · intro j e f hef he hf
      rcases e with ⟨i, s⟩
      rcases f with ⟨u, v⟩
      change i = u at hef
      subst u
      have hsv := scheduledStep_unique_zero (σ j i) (hvalid j i) s v he hf
      rw [hsv]
    · intro j g hr hc
      apply multi_event_connected hR htri (D j) (hD j) (σ j) (hvalid j)
        (fun f hcap hrail => hconn j f hcap ?_) g hr hc
      intro i hi
      apply hrail i
      intro z hz hzi
      subst i
      exact hi (hvalid j z.edge z hz)
  convert hp using 1
  rw [Nat.cast_sub htwo]
  push_cast
  ring

#print axioms triangle_balanced_schedule

end

end RailBridge.Subdivision
