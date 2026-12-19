import RailSplitNecessary

/-!
# Integer walk budgets as a finite system

The cut conditions depend only on support and parity. Multiplicities in {0, 1, 2}
suffice for each upper bound on the total edge use.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts

noncomputable section

private theorem reduced_cut_even_iff {V : Type} [Fintype V]
    [DecidableEq V] (a : V → V → ℕ) (g : V → Bool) :
    Even (railCut (fun u v ↦ reducedCount (a u v)) g) ↔ Even (railCut a g) := by
  let A := univ.filter fun u ↦ g u = true
  let B := univ.filter fun v ↦ g v = false
  simpa only [Finset.sum_product] using
    reduced_sum_even_iff (A ×ˢ B) (fun p ↦ a p.1 p.2)

private theorem reduced_cut_pos_iff {V : Type} [Fintype V]
    (a : V → V → ℕ) (g : V → Bool) :
    0 < railCut (fun u v ↦ reducedCount (a u v)) g ↔ 0 < railCut a g := by
  have hz (n : ℕ) : reducedCount n = 0 ↔ n = 0 := by
    simpa only [not_lt, Nat.le_zero] using not_congr (reducedCount_pos_iff n)
  classical
  simp only [railCut, Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff, hz]

/-- Each feasible walk budget has a witness from one finite set of rows. -/
theorem walk_packing_iff_rows {V : Type} [Fintype V] [DecidableEq V]
    (x : V → V → ℝ) (d : ℕ) (hd : 0 < d) (D : V × V → ℕ)
    (hD : ∀ u v, (d : ℝ) * x u v = D (u,v)) :
    ∃ J : Type, ∃ _ : Fintype J, ∃ L : J → V × V → ℕ,
      ∀ m b : ℕ, WalkPacking x m (b : ℝ) ↔
        ∃ f : Fin m → J, ∀ e, d * (∑ i, L (f i) e) ≤ b * D e := by
  classical
  let Good (a : V × V → Fin 3) : Prop :=
    (∀ u v, (a (u,v) : ℕ) = a (v,u)) ∧
      ∀ g, PathSubtour.Nonconstant g →
        2 ≤ railCut (fun u v ↦ (a (u,v) : ℕ)) g ∧
          Even (railCut (fun u v ↦ (a (u,v) : ℕ)) g)
  let J := {a : V × V → Fin 3 // Good a}
  letI : Fintype J := Fintype.ofFinite J
  let L : J → V × V → ℕ := fun a e ↦ a.1 e
  refine ⟨J, inferInstance, L, fun m b ↦ ?_⟩
  constructor
  · rintro ⟨a, hs, hc, hb⟩
    let f : Fin m → J := fun j ↦ ⟨fun e ↦ ⟨reducedCount (a j e.1 e.2),
      Nat.lt_succ_of_le (reducedCount_le_two _)⟩, ?_⟩
    · refine ⟨f, fun e ↦ ?_⟩
      calc
        d * (∑ i, L (f i) e) ≤ d * (∑ i, a i e.1 e.2) :=
          Nat.mul_le_mul_left d (sum_le_sum fun i hi ↦ reducedCount_le _)
        _ ≤ b * D e := by
          have hreal := hb e.1 e.2
          norm_num only [Nat.cast_sum] at hreal
          have hreal' : ((d * ∑ i, a i e.1 e.2 : ℕ) : ℝ) ≤
              (b * D e : ℕ) := by
            have heq := hD e.1 e.2
            norm_num only [Nat.cast_mul, Nat.cast_sum]
            calc
              (d : ℝ) * ∑ x, (a x e.1 e.2 : ℝ) ≤
                  (d : ℝ) * ((b : ℝ) * x e.1 e.2) :=
                mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg d)
              _ = (b : ℝ) * D e := by rw [← heq]; ring
          exact_mod_cast hreal'
    · constructor
      · intro u v
        simp only
        rw [hs j u v]
      · intro g hg
        change 2 ≤ railCut (fun u v ↦ reducedCount (a j u v)) g ∧
          Even (railCut (fun u v ↦ reducedCount (a j u v)) g)
        have hold := hc j g hg
        have he : Even (railCut (fun u v ↦ reducedCount (a j u v)) g) :=
          (reduced_cut_even_iff (a j) g).2 hold.2
        have hp : 0 < railCut (fun u v ↦ reducedCount (a j u v)) g :=
          (reduced_cut_pos_iff (a j) g).2 (by omega)
        obtain ⟨k, hk⟩ := he
        exact ⟨by omega, ⟨k, hk⟩⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun i u v ↦ L (f i) (u,v), ?_, ?_, ?_⟩
    · intro i u v
      exact (f i).2.1 u v
    · intro i g hg
      exact (f i).2.2 g hg
    · intro u v
      have hcap := hf (u,v)
      have hcast : ((d * ∑ i, L (f i) (u,v) : ℕ) : ℝ) ≤
          (b * D (u,v) : ℕ) := by exact_mod_cast hcap
      calc
        (((∑ i, L (f i) (u,v) : ℕ) : ℕ) : ℝ) ≤ (b : ℝ) * x u v := by
          have heq := hD u v
          norm_num only [Nat.cast_mul, Nat.cast_sum] at hcast
          have hdR : (0 : ℝ) < d := by exact_mod_cast hd
          norm_num only [Nat.cast_sum]
          apply (mul_le_mul_left hdR).mp
          calc
            (d : ℝ) * ∑ i, (L (f i) (u,v) : ℝ) ≤
                (b : ℝ) * D (u,v) := hcast
            _ = (d : ℝ) * ((b : ℝ) * x u v) := by rw [← heq]; ring

private theorem internal_even {V : Type} [Fintype V] [DecidableEq V]
    (a : V → V → ℕ) (hs : ∀ u v, a u v = a v u) (hd : ∀ u, a u u = 0)
    (S : Finset V) : Even (∑ u ∈ S, ∑ v ∈ S, a u v) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert u S hu ih =>
      have hrev : (∑ v ∈ S, a v u) = ∑ v ∈ S, a u v := by
        exact sum_congr rfl fun v hv ↦ hs v u
      simp only [sum_insert hu, hd, zero_add]
      rw [sum_add_distrib, hrev, Nat.even_add, Nat.even_add]
      tauto

private theorem cut_even {V : Type} [Fintype V] [DecidableEq V]
    (a : V → V → ℕ) (hs : ∀ u v, a u v = a v u) (hd : ∀ u, a u u = 0)
    (hr : ∀ u, Even (∑ v, a u v)) (g : V → Bool) : Even (railCut a g) := by
  let S := univ.filter fun u ↦ g u = true
  have hfalse : univ.filter (fun u ↦ g u = false) = Sᶜ := by
    ext u
    cases h : g u <;> simp [S, h]
  have hrows : Even (∑ u ∈ S, ∑ v, a u v) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert u S hu ih =>
        rw [sum_insert hu]
        simp only [Nat.even_add, hr u, ih]
  have hsplit : (∑ u ∈ S, ∑ v, a u v) =
      (∑ u ∈ S, ∑ v ∈ S, a u v) + railCut a g := by
    unfold railCut
    rw [show univ.filter (fun u ↦ g u = true) = S from rfl, hfalse,
      ← sum_add_distrib]
    exact sum_congr rfl fun u hu ↦ (sum_add_sum_compl S (a u)).symm
  rw [hsplit, Nat.even_add] at hrows
  exact hrows.mp (internal_even a hs hd S)

/-- An integral multiple of a subtour point is one connected even walk. -/
theorem walk_packing_diagonal {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) {d : ℕ} (hd : 0 < d)
    (D : V × V → ℕ) (hD : ∀ u v, (d : ℝ) * x u v = D (u,v)) (m : ℕ) :
    WalkPacking x m ((d : ℝ) * m) := by
  have hsym (u v : V) : D (u,v) = D (v,u) := by
    apply Nat.cast_injective (R := ℝ)
    rw [← hD, ← hD, hx.symm]
  have hdiag (u : V) : D (u,u) = 0 := by
    apply Nat.cast_injective (R := ℝ)
    rw [← hD, hx.diag_zero]
    simp
  have hrow (u : V) : ∑ v, D (u,v) = 2 * d := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sum]
    simp_rw [← hD]
    rw [← mul_sum, hx.row_sum]
    push_cast
    ring
  refine ⟨fun _ u v ↦ D (u,v), fun _ ↦ hsym, ?_, ?_⟩
  · intro j g hg
    let S := univ.filter fun u ↦ g u = true
    have hSne : S.Nonempty := by
      obtain ⟨u,v,huv⟩ := hg
      by_cases hu : g u = true
      · exact ⟨u, by simp [S, hu]⟩
      · have hv : g v = true := by
          cases gu : g u <;> cases gv : g v <;> simp_all
        exact ⟨v, by simp [S, hv]⟩
    have hSprop : S ≠ univ := by
      obtain ⟨u,v,huv⟩ := hg
      by_cases hu : g u = false
      · intro hSuniv
        have : u ∈ S := hSuniv.symm ▸ mem_univ u
        simp [S, hu] at this
      · have hv : g v = false := by
          cases gu : g u <;> cases gv : g v <;> simp_all
        intro hSuniv
        have : v ∈ S := hSuniv.symm ▸ mem_univ v
        simp [S, hv] at this
    have hfalse : univ.filter (fun u ↦ g u = false) = Sᶜ := by
      ext u
      cases h : g u <;> simp [S, h]
    have hcast : (railCut (fun u v ↦ D (u,v)) g : ℝ) =
        (d : ℝ) * cutWeight x S := by
      unfold railCut cutWeight crossWeight
      rw [show univ.filter (fun u ↦ g u = true) = S from rfl, hfalse]
      simp_rw [Nat.cast_sum, ← hD]
      simp only [mul_sum]
    have hlower : 2 ≤ railCut (fun u v ↦ D (u,v)) g := by
      have hs := hx.subtour S hSne hSprop
      have : (2 : ℝ) ≤ railCut (fun u v ↦ D (u,v)) g := by
        rw [hcast]
        have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith
      exact_mod_cast this
    exact ⟨hlower, cut_even (fun u v ↦ D (u,v)) hsym hdiag
      (fun u ↦ ⟨d, by rw [hrow u]; omega⟩) g⟩
  · intro u v
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h := hD u v
    push_cast
    nlinarith

#print axioms walk_packing_iff_rows
#print axioms walk_packing_diagonal

end

end RailBridge.Subdivision
