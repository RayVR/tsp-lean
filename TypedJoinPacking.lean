import JoinPacking

/-!
# Gluing lists with boundary types

States can pair only when their boundary types agree. Within each type, the
usual obstruction count is the exact condition for a connected pairing.
-/

namespace RailBridge.Join

open Finset TSPRealTours

noncomputable section

variable {I J T V W : Type} [Fintype I] [Fintype J]
  {n : ℕ} {E : I → Type} {F : J → Type}
  [∀ i, Fintype (E i)] [∀ j, Fintype (F j)]
  {e : ∀ i, E i → V × V} {d : ∀ j, F j → W × W}
  {a : Fin n → V} {b : Fin n → W}

open Classical in
/-- Boundary types split the pairing problem into independent fibers. -/
theorem typed_pairing_iff (hn : n = 2 ∨ n = 4)
    (hl : ∀ i, Attached (e i) a) (hr : ∀ j, Attached (d j) b)
    (typeL : I → T) (typeR : J → T) :
    (∃ σ : I ≃ J, ∀ i, typeL i = typeR (σ i) ∧
      Connected (edges (e i) a (d (σ i)) b) univ) ↔
    (∀ t, Fintype.card {i // typeL i = t} =
      Fintype.card {j // typeR j = t}) ∧
      ∀ t s,
        (univ.filter fun i : {i // typeL i = t} ↦ Obstructs (e i.1) a s).card +
          (univ.filter fun j : {j // typeR j = t} ↦ Obstructs (d j.1) b s).card ≤
            Fintype.card {i // typeL i = t} := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    let τ (t : T) : {i // typeL i = t} ≃ {j // typeR j = t} :=
      σ.subtypeEquiv fun i ↦ by rw [← (hσ i).1]
    have hcard (t : T) : Fintype.card {i // typeL i = t} =
        Fintype.card {j // typeR j = t} := Fintype.card_congr (τ t)
    refine ⟨hcard, ?_⟩
    intro t
    apply (pairing_iff hn (fun i : {i // typeL i = t} ↦ hl i.1)
      (fun j : {j // typeR j = t} ↦ hr j.1) (hcard t)).1
    refine ⟨τ t, ?_⟩
    intro i
    simpa [τ] using (hσ i.1).2
  · rintro ⟨hcard, hm⟩
    have hfiber (t : T) :
        ∃ σ : {i // typeL i = t} ≃ {j // typeR j = t},
          ∀ i, Connected (edges (e i.1) a (d ((σ i).1)) b) univ :=
      (pairing_iff hn (fun i : {i // typeL i = t} ↦ hl i.1)
        (fun j : {j // typeR j = t} ↦ hr j.1) (hcard t)).2 (hm t)
    choose τ hτ using hfiber
    let σ : I ≃ J := (Equiv.sigmaFiberEquiv typeL).symm |>.trans
      ((Equiv.sigmaCongrRight τ).trans (Equiv.sigmaFiberEquiv typeR))
    refine ⟨σ, ?_⟩
    intro i
    change typeL i = typeR ((τ (typeL i) ⟨i, rfl⟩).1) ∧
      Connected (edges (e i) a (d ((τ (typeL i) ⟨i, rfl⟩).1)) b) univ
    exact ⟨(τ (typeL i) ⟨i, rfl⟩).2.symm, hτ (typeL i) ⟨i, rfl⟩⟩

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

open Classical in
/-- Type-compatible integer lists glue to tours with unchanged list marginals. -/
theorem typed_paired_tours (hn : n = 2 ∨ n = 4)
    (hl : ∀ i, Attached (e i) a) (hr : ∀ j, Attached (d j) b)
    (typeL : I → T) (typeR : J → T)
    (hcard : ∀ t, Fintype.card {i // typeL i = t} =
      Fintype.card {j // typeR j = t})
    (hm : ∀ t s,
      (univ.filter fun i : {i // typeL i = t} ↦ Obstructs (e i.1) a s).card +
        (univ.filter fun j : {j // typeR j = t} ↦ Obstructs (d j.1) b s).card ≤
          Fintype.card {i // typeL i = t})
    (r : V ⊕ W) :
    ∃ (σ : I ≃ J) (l : I → List (V ⊕ W)),
      (∀ i, typeL i = typeR (σ i)) ∧
      (∀ i, Connected (edges (e i) a (d (σ i)) b) univ) ∧
      (∀ i, IsTour r (l i)) ∧
      ∀ c : V ⊕ W → V ⊕ W → ℝ, (∀ x y, c x y = c y x) →
        (∀ x, c x x = 0) → (∀ x y z, c x z ≤ c x y + c y z) →
        (∑ i, pathCost c r (l i) r) ≤
          (∑ i, ∑ x, c (.inl (e i x).1) (.inl (e i x).2)) +
          (∑ j, ∑ y, c (.inr (d j y).1) (.inr (d j y).2)) +
          Fintype.card I * ∑ k, c (.inl (a k)) (.inr (b k)) := by
  classical
  obtain ⟨σ, hσ⟩ := (typed_pairing_iff hn hl hr typeL typeR).2 ⟨hcard, hm⟩
  choose l ht hcost using fun i ↦
    joint_tour (by omega : 0 < n) hl hr r i (σ i) (hσ i).2
  refine ⟨σ, l, fun i ↦ (hσ i).1, fun i ↦ (hσ i).2, ht, ?_⟩
  intro c hs hz htri
  have h := sum_le_sum (s := univ) fun i _ ↦ hcost i c hs hz htri
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← add_assoc] at h
  have he := Equiv.sum_comp σ (fun j ↦ ∑ y, c (.inr (d j y).1) (.inr (d j y).2))
  rw [he] at h
  exact h

#print axioms typed_pairing_iff
#print axioms typed_paired_tours

end

end RailBridge.Join
