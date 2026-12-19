import FiveCirculant
import MarkedCycles

/-!
# Circulant graph of degree 6

This file gives the bipartite six-regular graph with offsets `0`, `1`, `2`, `3`, `4`, and `5` modulo `n` for `6 ≤ n`.
Three pairs of offsets divide the rails into three disjoint sets.
Each cycle order separates the two rails of each pair.
-/

namespace CircuitSwitch.Circulant

open Finset

/-- Give the pair index of each offset: `{0, 5}` to `0`, `{1, 2}` to `1`, and `{3, 4}` to `2`. -/
def hue : Fin 6 → Fin 3 := ![0, 1, 1, 2, 2, 0]

/-- The set of rails with pair index `j`. -/
def pairLayer (n : ℕ) (j : Fin 3) : Finset (Fin n × Fin 6) :=
  univ.filter fun e => hue e.2 = j

/-- An explicit cyclic order on `Fin 6` that separates the three pairs. -/
def sepOrder : Equiv.Perm (Fin 6) :=
  (Equiv.swap 0 1).trans (Equiv.swap 2 3)

/-- The order `sepOrder` separates adjacent ports of the same pair. -/
theorem sepOrder_sep : ∀ k : Fin 6, hue (sepOrder.symm k) ≠ hue (sepOrder.symm (k + 1)) := by
  decide

/-- There is an order that separates the three pairs at all sites. -/
theorem exists_sep_order (n : ℕ) :
    ∃ o : Bool × Fin n → Equiv.Perm (Fin 6),
      ∀ i k, hue ((o i).symm k) ≠ hue ((o i).symm (k + 1)) :=
  ⟨fun _ => sepOrder, fun _ => sepOrder_sep⟩

variable {n : ℕ} [NeZero n]

/-- Remove one pair of offsets. Three consecutive shifts remain. -/
theorem after_pair (hn : 6 ≤ n) (j : Fin 3) :
    After (site (n := n) (d := 6)) (pairLayer n j) := by
  let a : Fin 3 → ℕ := ![1, 3, 0]
  apply ring_three_connected (by omega) (a j : Fin n)
  intro u l
  have ha : a j + l.val < 6 := by
    revert j l
    unfold a
    decide
  let m : Fin 6 := ⟨a j + l.val, ha⟩
  refine ⟨(u, m), ?_, rfl, ?_⟩
  · simp only [pairLayer, mem_filter, mem_univ, true_and]
    have hneq : ∀ j l : Fin 3, (h : a j + l.val < 6) → hue ⟨a j + l.val, h⟩ ≠ j := by
      unfold a
      decide
    exact hneq j l ha
  · simp [site, m, Nat.cast_add, add_assoc]

open RailBridge RailBridge.Subdivision RailMixture FractionalCuts TourCertificate

/-- The order can be different at each of the `2n` hexagons when adjacent ports have different pair indexes. -/
theorem six_expansion {W : Type} [Fintype W] [DecidableEq W]
    (hn : 6 ≤ n) (o : Bool × Fin n → Equiv.Perm (Fin 6))
    (hsep : ∀ i k, hue ((o i).symm k) ≠ hue ((o i).symm (k + 1)))
    (r : W) (L : Fin n × Fin 6 → List W) (hall : ∀ e, (L e).Nodup)
    (hdisj : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length)
    (hcard : 3 ≤ Fintype.card W) :
    ∃ C : Equiv.Perm ((Fin n × Fin 6) × Bool),
      (∀ z, site (C z) = site z ∧
        o (site (C z)) (C z).1.2 = o (site z) z.1.2 + 1) ∧
    ∃ x : W → W → ℝ, SubtourFeasible x ∧
      (∀ c : W → W → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ e, line c (L e)) + portSum r L C c / 2) ∧
      ∃ t : ℕ, 0 < t ∧ EqualTours r x t ∧ ∃ F : Fin (3*t) → W → W → ℕ,
        (∀ j u v, F j u v = F j v u) ∧
        (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (F j) g ∧ Even (railCut (F j) g)) ∧
        ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) = 4 * t * x u v := by
  obtain ⟨p, hp⟩ := order o
  let u : Equiv.Perm ((Bool × Fin n) × Fin 6) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)
  let C := (p.trans u).trans p.symm
  have hc (z) : p (C z) = ((p z).1, (p z).2 + 1) := by
    change p (p.symm (u (p z))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  let q : (Σ _ : Bool × Fin n, Fin 6) ≃ ((Fin n × Fin 6) × Bool) :=
    (Equiv.sigmaEquivProd (Bool × Fin n) (Fin 6)).trans p.symm
  have hqs : (fun z => (q.symm z).1) = site := by
    funext z
    simp [q, hp]
  have hqC : ∀ i (k : Fin 6), C (q ⟨i, k⟩) = q ⟨i, k + 1⟩ := by
    intro i k
    change p.symm (u (p (p.symm (i, k)))) = p.symm (i, k + 1)
    rw [Equiv.apply_symm_apply]
    rfl
  have hq2 : ∀ i (k : Fin 6), (q ⟨i, k⟩).1.2 = (o i).symm k := by
    intro i k
    have hpk : p (q ⟨i, k⟩) = (i, k) := by
      change p (p.symm (i, k)) = (i, k)
      exact Equiv.apply_symm_apply p (i, k)
    rw [hp] at hpk
    have hs : site (q ⟨i, k⟩) = i := congrArg Prod.fst hpk
    have ho : o (site (q ⟨i, k⟩)) (q ⟨i, k⟩).1.2 = k := congrArg Prod.snd hpk
    rw [hs] at ho
    exact (Equiv.eq_symm_apply (o i)).mpr ho
  have h4 : ∀ j i, (univ.filter fun k : Fin 6 => (q ⟨i, k⟩).1 ∉ pairLayer n j).card = 4 := by
    intro j i
    have hcard_hue : ∀ j : Fin 3, (univ.filter fun m : Fin 6 => hue m ≠ j).card = 4 := by
      decide
    rw [← hcard_hue j]
    refine card_bij (fun k _ => (o i).symm k) ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_univ, true_and, pairLayer] at hk ⊢
      rwa [← hq2 i k]
    · intro k₁ _ k₂ _ h
      exact (o i).symm.injective h
    · intro m hm
      refine ⟨o i m, ?_, (o i).symm_apply_apply m⟩
      simp only [mem_filter, mem_univ, true_and, pairLayer] at hm ⊢
      rwa [hq2 i (o i m), (o i).symm_apply_apply]
  have ha : ∀ j (z : (Fin n × Fin 6) × Bool), z.1 ∈ pairLayer n j → (C z).1 ∉ pairLayer n j := by
    intro j z hz hCz
    obtain ⟨⟨i, k⟩, rfl⟩ := q.surjective z
    rw [hqC] at hCz
    simp only [pairLayer, mem_filter, mem_univ, true_and, hq2] at hz hCz
    exact hsep i k (hz.trans hCz.symm)
  have hdisj_pair : ∀ j k : Fin 3, j ≠ k → Disjoint (pairLayer n j) (pairLayer n k) := by
    intro j k hjk
    rw [disjoint_left]
    intro e hj hk
    exact hjk (((mem_filter.mp hj).2).symm.trans (mem_filter.mp hk).2)
  refine ⟨C, fun z => ?_, marked_cycle_expansion (fun _ => 6) q C hqC
    (hqs ▸ simple hn) (pairLayer n) (fun j => hqs ▸ after_pair hn j) h4 ha
    (fun _ => (1 / 3 : ℝ)) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_three])
    (three_marks (pairLayer n) hdisj_pair) r L hall hdisj hcover hL hcard⟩
  simpa only [hp, Prod.mk.injEq] using hc z

#print axioms six_expansion
#print axioms after_pair
#print axioms exists_sep_order
#print axioms sepOrder_sep

end CircuitSwitch.Circulant
