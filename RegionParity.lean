import EvenLoads
import JoinExpandedGraph

/-!
# Parity and connectivity after regional substitution

The external loads select an even set of ports in each region. A local load
with the same odd-degree ports gives an even connected load on the expansion.
-/

namespace RailBridge.Join

open Finset
open RailBridge.Subdivision

noncomputable section

private def portLoad {V E : Type} [Fintype E] [DecidableEq V]
    (g : E → V × V) (t : E → Fin 4 × Fin 4) (a : E → ℕ)
    (v : V) (i : Fin 4) : ℕ :=
  ∑ e, ((if (g e).1 = v ∧ (t e).1 = i then a e else 0) +
    if (g e).2 = v ∧ (t e).2 = i then a e else 0)

private def loadPortMask {V E : Type} [Fintype E] [DecidableEq V]
    (g : E → V × V) (t : E → Fin 4 × Fin 4) (a : E → ℕ)
    (v : V) : Finset (Fin 4) :=
  univ.filter fun i ↦ Odd (portLoad g t a v i)

private theorem sum_portLoad {V E : Type} [Fintype E] [DecidableEq V]
    (g : E → V × V) (t : E → Fin 4 × Fin 4) (a : E → ℕ)
    (v : V) : ∑ i, portLoad g t a v i = loadDegree g a v := by
  unfold portLoad loadDegree
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_add_distrib]
  by_cases h₁ : (g e).1 = v <;> by_cases h₂ : (g e).2 = v <;>
    simp [h₁, h₂]

private theorem portMask_even {V E : Type} [Fintype E] [DecidableEq V]
    (g : E → V × V) (t : E → Fin 4 × Fin 4) (a : E → ℕ)
    (heven : ∀ v, Even (loadDegree g a v)) (v : V) :
    Even (loadPortMask g t a v).card := by
  have hsum : Even (∑ i, portLoad g t a v i) := by
    rw [sum_portLoad]
    exact heven v
  rw [show (∑ i, portLoad g t a v i) =
      ∑ i ∈ (univ : Finset (Fin 4)), portLoad g t a v i by simp] at hsum
  rw [Finset.even_sum_iff_even_card_odd] at hsum
  simpa [loadPortMask] using hsum

private theorem external_degree {V E W : Type} [Fintype E] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (g : E → V × V) (t : E → Fin 4 × Fin 4) (a : E → ℕ)
    (p : Fin 4 → W) (v : V) (w : W) :
    (∑ e, ((if (g e).1 = v ∧ p (t e).1 = w then a e else 0) +
      if (g e).2 = v ∧ p (t e).2 = w then a e else 0)) =
      ∑ i, if p i = w then portLoad g t a v i else 0 := by
  unfold portLoad
  have hselect (q : Fin 4) (n : ℕ) :
      (∑ i, if p i = w then if q = i then n else 0 else 0) =
        if p q = w then n else 0 := by
    calc
      _ = ∑ i, if q = i then (if p i = w then n else 0) else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hi : q = i <;> simp [hi]
      _ = _ := Fintype.sum_ite_eq q _
  symm
  calc
    _ = ∑ i, ∑ e, if p i = w then
        ((if (g e).1 = v ∧ (t e).1 = i then a e else 0) +
          if (g e).2 = v ∧ (t e).2 = i then a e else 0) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : p i = w <;> simp [hi]
    _ = ∑ e, ∑ i, if p i = w then
        ((if (g e).1 = v ∧ (t e).1 = i then a e else 0) +
          if (g e).2 = v ∧ (t e).2 = i then a e else 0) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro e _
      calc
        _ = ∑ i, ((if p i = w then
              (if (g e).1 = v ∧ (t e).1 = i then a e else 0) else 0) +
            if p i = w then
              (if (g e).2 = v ∧ (t e).2 = i then a e else 0) else 0) := by
          apply sum_congr rfl
          intro i _
          by_cases hi : p i = w <;> simp [hi]
        _ = (∑ i, if p i = w then
              (if (g e).1 = v ∧ (t e).1 = i then a e else 0) else 0) +
            ∑ i, if p i = w then
              (if (g e).2 = v ∧ (t e).2 = i then a e else 0) else 0 :=
          sum_add_distrib
        _ = _ := by
          by_cases h₁ : (g e).1 = v <;> by_cases h₂ : (g e).2 = v
          all_goals simp only [h₁, h₂, true_and, false_and, if_true, if_false]
          all_goals simp [hselect]

private theorem one_port_sum {W : Type} [DecidableEq W]
    (p : Fin 4 → W) (hp : Function.Injective p) (q : Fin 4 → ℕ)
    (i : Fin 4) : ∑ j, (if p j = p i then q j else 0) = q i := by
  calc
    _ = ∑ j, (if j = i then q j else 0) := by
      apply sum_congr rfl
      intro j _
      by_cases hji : j = i
      · simp [hji]
      · have hpji : p j ≠ p i := fun h ↦ hji (hp h)
        simp [hji, hpji]
    _ = q i := Fintype.sum_ite_eq' i q

theorem region_parity {V E W D : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W]
    [Fintype D] [DecidableEq D]
    (g : E → V × V) (a : E → ℕ)
    (haEven : ∀ v, Even (loadDegree g a v))
    (haConn : Connected g (univ.filter fun e ↦ 0 < a e))
    (t : E → Fin 4 × Fin 4) (d : D → W × W)
    (p : Fin 4 → W) (hp : Function.Injective p) :
    ∃ S : V → Finset (Fin 4),
      (∀ v, Even (S v).card) ∧
      ∀ b : V → D → ℕ,
        (∀ v, Connected d (univ.filter fun e ↦ 0 < b v e)) →
        (∀ v w, Odd (loadDegree d (b v) w) ↔ ∃ i ∈ S v, p i = w) →
        let G := expansion g t (fun _ ↦ W) (fun _ ↦ D)
          (fun _ ↦ d) (fun _ ↦ p)
        let c : E ⊕ (Σ _ : V, D) → ℕ := Sum.elim a (fun e ↦ b e.1 e.2)
        (∀ x, Even (loadDegree G c x)) ∧
          Connected G (univ.filter fun e ↦ 0 < c e) := by
  let S := loadPortMask g t a
  refine ⟨S, fun v ↦ portMask_even g t a haEven v, ?_⟩
  intro b hbConn hbOdd
  dsimp only
  let G := expansion g t (fun _ ↦ W) (fun _ ↦ D)
    (fun _ ↦ d) (fun _ ↦ p)
  let c : E ⊕ (Σ v, D) → ℕ := Sum.elim a (fun e ↦ b e.1 e.2)
  constructor
  · rintro ⟨v, w⟩
    have hdegree : loadDegree G c ⟨v, w⟩ =
        loadDegree d (b v) w +
          ∑ i, if p i = w then portLoad g t a v i else 0 := by
      unfold loadDegree G c
      simp only [Fintype.sum_sum_type, Fintype.sum_sigma, expansion, external,
        Sum.elim_inl, Sum.elim_inr]
      have hext :
          (∑ e, ((if (⟨(g e).1, p (t e).1⟩ : Σ _ : V, W) = ⟨v, w⟩
              then a e else 0) +
            if (⟨(g e).2, p (t e).2⟩ : Σ _ : V, W) = ⟨v, w⟩
              then a e else 0)) =
            ∑ i, if p i = w then portLoad g t a v i else 0 := by
        simpa only [Sigma.mk.inj_iff, heq_eq_eq] using
          external_degree g t a p v w
      have hint :
          (∑ u, ∑ e, ((if (⟨u, (d e).1⟩ : Σ _ : V, W) = ⟨v, w⟩
              then b u e else 0) +
            if (⟨u, (d e).2⟩ : Σ _ : V, W) = ⟨v, w⟩
              then b u e else 0)) = loadDegree d (b v) w := by
        unfold loadDegree
        rw [Fintype.sum_eq_single v]
        · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
        · intro u huv
          apply sum_eq_zero
          intro e _
          have h₁ : (⟨u, (d e).1⟩ : Σ _ : V, W) ≠ ⟨v, w⟩ :=
            fun h ↦ huv (Sigma.mk.inj h).1
          have h₂ : (⟨u, (d e).2⟩ : Σ _ : V, W) ≠ ⟨v, w⟩ :=
            fun h ↦ huv (Sigma.mk.inj h).1
          simp [h₁, h₂]
      rw [hext, hint]
      change (∑ i, if p i = w then portLoad g t a v i else 0) +
          loadDegree d (b v) w = loadDegree d (b v) w +
            ∑ i, if p i = w then portLoad g t a v i else 0
      exact Nat.add_comm _ _
    rw [hdegree]
    by_cases ho : Odd (loadDegree d (b v) w)
    · obtain ⟨i, hiS, hiw⟩ := (hbOdd v w).mp ho
      have hport : Odd (portLoad g t a v i) := by
        exact (mem_filter.mp hiS).2
      have hsum : ∑ j, (if p j = w then portLoad g t a v j else 0) =
          portLoad g t a v i := by
        subst w
        exact one_port_sum p hp _ i
      rw [hsum]
      exact ho.add_odd hport
    · have hlocal : Even (loadDegree d (b v) w) := Nat.not_odd_iff_even.mp ho
      have heach (i : Fin 4) : Even (if p i = w then portLoad g t a v i else 0) := by
        by_cases hiw : p i = w
        · rw [if_pos hiw]
          apply Nat.not_odd_iff_even.mp
          intro hi
          have hiS : i ∈ S v := mem_filter.mpr ⟨mem_univ i, hi⟩
          exact ho ((hbOdd v w).mpr ⟨i, hiS, hiw⟩)
        · simp [hiw]
      have hsum : Even (∑ i, if p i = w then portLoad g t a v i else 0) := by
        exact Finset.even_sum _ fun i _ ↦ heach i
      exact hlocal.add hsum
  · intro f hf
    have hlocal (v : V) (u w : W) : f ⟨v, u⟩ = f ⟨v, w⟩ := by
      apply hbConn v (fun x ↦ f ⟨v, x⟩)
      · intro e he
        apply hf (.inr ⟨v, e⟩)
        simp only [mem_filter, mem_univ, true_and, c, Sum.elim_inr]
        exact (mem_filter.mp he).2
    have hbase (u v : V) : f ⟨u, p 0⟩ = f ⟨v, p 0⟩ := by
      apply haConn (fun x ↦ f ⟨x, p 0⟩)
      · intro e he
        exact (hlocal _ _ _).trans ((hf (.inl e) (by
          simp only [mem_filter, mem_univ, true_and, c, Sum.elim_inl]
          exact (mem_filter.mp he).2)).trans (hlocal _ _ _))
    rintro ⟨u, x⟩ ⟨v, y⟩
    exact (hlocal u x (p 0)).trans ((hbase u v).trans (hlocal v (p 0) y))

#print axioms region_parity

end

end RailBridge.Join
