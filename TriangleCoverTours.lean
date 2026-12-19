import CapWalk
import SquareWalk
import TriangleChoice

/-!
# Tours from balanced triangle choices

Each choice uses two copies of one rail in each cap triangle.
The selected cap edges give a connected even expansion.
Balanced choices give the required mean before shortcuts.
-/

namespace RailBridge

open Finset TSPRealTours RailMixture

noncomputable section

variable {I V J : Type} [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V] [Nontrivial V]
  [Fintype J]

theorem triangle_choice_connected
    (R : Equiv.Perm (I × Bool)) (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) (D : Finset I)
    (hD : ∀ p,
      (if p.1 ∈ D then 1 else 0) +
        (if (R p).1 ∈ D then 1 else 0) +
        (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ)) :
    Connected (fun p : I × Bool => (p.1, (R p).1)) (triangleChoice R D ∅) := by
  intro g hg a b
  by_contra hab
  have hDsym : ∀ q ∈ trianglePorts R,
      (if q.1 ∈ D then 1 else 0) +
        (if (R q).1 ∈ D then 1 else 0) +
        (if (R.symm q).1 ∈ D then 1 else 0) = (1 : ℕ) := by
    intro q _
    rw [show R.symm q = R (R q) by apply R.injective; simpa using (htri q).symm]
    exact hD q
  have hlinks := triangle_links R D ∅ hDsym g hg
  have hc := h4 g ⟨a, b, hab⟩
  obtain ⟨p, hp⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) hc)
  have hne := (mem_filter.mp hp).2
  have hm : p ∈ trianglePorts R := by simp [trianglePorts, htri]
  exact hne (hlinks p (mem_union_right ∅ hm))

/-- A balanced weighted choice gives a fixed family of tours. -/
theorem triangle_weighted_tours
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (R : Equiv.Perm (I × Bool)) (_hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hwsum : ∑ j, w j = 1)
    (D : J → Finset I)
    (hD : ∀ j p,
      (if p.1 ∈ D j then 1 else 0) +
        (if (R p).1 ∈ D j then 1 else 0) +
        (if (R (R p)).1 ∈ D j then 1 else 0) = (1 : ℕ))
    (hbalance : ∀ i,
      (∑ j, w j * if i ∈ D j then 1 else 0) = (1 : ℝ) / 3) :
    ∃ l : J → List V, (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        (∀ a, c a a = 0) → (∀ a b d, c a d ≤ c a b + c b d) →
        (∑ j, w j * pathCost c r (l j) r) ≤
          (4 : ℝ) / 3 * ((∑ i, line c (L i)) + portSum r L R c / 2) := by
  classical
  let tag : I × Bool → I × I := fun p ↦ (p.1, (R p).1)
  let link : I × Bool → V × V := fun p ↦
    (portCity r L p, portCity r L (R p))
  let S : J → Finset (I × Bool) := fun j ↦ triangleChoice R (D j) ∅
  have hsymm (p : I × Bool) : R.symm p = R (R p) := by
    apply R.injective
    simpa using (htri p).symm
  have hsymm₂ (p : I × Bool) : R.symm (R.symm p) = R p := by
    apply R.injective
    simpa using hsymm p
  have hports (p : I × Bool) : p ∈ trianglePorts R := by
    simp [trianglePorts, htri]
  have hdegree (j : J) (p : I × Bool) :
      (portDegree R (S j) p : ZMod 2) = if p.1 ∈ D j then 0 else 1 := by
    have hd := hD j p
    have hpS : p ∈ S j ↔ (R (R p)).1 ∉ D j := by
      simp [S, triangleChoice, hports, hsymm]
    have hsS : R.symm p ∈ S j ↔ (R p).1 ∉ D j := by
      simp [S, triangleChoice, hports, hsymm₂]
    have htwo : (2 : ZMod 2) = 0 := by decide
    by_cases h₀ : p.1 ∈ D j <;>
      by_cases h₁ : (R p).1 ∈ D j <;>
      by_cases h₂ : (R (R p)).1 ∈ D j <;>
      simp [portDegree, hpS, hsS, h₀, h₁, h₂, htwo] at hd ⊢
  have hloc (p : I × Bool) :
      (link p).1 ∈ L (tag p).1 ∧ (link p).2 ∈ L (tag p).2 := by
    exact ⟨portCity_mem r L hL p, portCity_mem r L hL (R p)⟩
  have hconn (j : J) : Connected tag (S j ∪ ∅) := by
    rw [union_empty]
    exact triangle_choice_connected R h4 htri (D j) (hD j)
  have hparity (j : J) (f : V → ZMod 2) :
      (∑ p ∈ S j, (f (link p).1 + f (link p).2)) =
        ∑ i ∈ (D j)ᶜ, (f (H r L i) + f (RailMixture.D r L i)) := by
    simpa [link, portCity] using
      factor_parity R (S j) (D j) (hdegree j) (f ∘ portCity r L)
  choose l hl hb using fun j ↦
    fixed_walk r L hcover hL tag link hloc (D j)ᶜ (S j) ∅
      (hparity j) (hconn j)
  refine ⟨l, hl, fun c hc h0 ht ↦ ?_⟩
  have hbound (j : J) := hb j c hc h0 ht
  simp only [sum_empty, mul_zero, add_zero, compl_compl] at hbound
  have hsum := sum_le_sum (s := univ) fun j _ ↦
    mul_le_mul_of_nonneg_left (hbound j) (hw j)
  have hbase : (∑ j : J, w j * ∑ i, line c (L i)) = ∑ i, line c (L i) := by
    rw [← sum_mul, hwsum, one_mul]
  have hline :
      (∑ j : J, w j * ∑ i ∈ D j, line c (L i)) =
        (1 : ℝ) / 3 * ∑ i, line c (L i) := by
    calc
      (∑ j : J, w j * ∑ i ∈ D j, line c (L i)) =
          ∑ j : J, ∑ i, w j * if i ∈ D j then line c (L i) else 0 := by
        apply sum_congr rfl
        intro j _
        rw [mul_sum]
        calc
          (∑ i ∈ D j, w j * line c (L i)) =
              ∑ i, if i ∈ D j then w j * line c (L i) else 0 := by
            rw [← sum_filter]
            congr 1
            ext i
            simp
          _ = _ := by
            apply sum_congr rfl
            intro i _
            by_cases hi : i ∈ D j <;> simp [hi]
      _ = ∑ i, ∑ j : J, w j * if i ∈ D j then line c (L i) else 0 := sum_comm
      _ = ∑ i, ((1 : ℝ) / 3) * line c (L i) := by
        apply sum_congr rfl
        intro i _
        calc
          (∑ j : J, w j * if i ∈ D j then line c (L i) else 0) =
              (∑ j, w j * if i ∈ D j then 1 else 0) * line c (L i) := by
            rw [sum_mul]
            apply sum_congr rfl
            intro j _
            by_cases hi : i ∈ D j <;> simp [hi]
          _ = ((1 : ℝ) / 3) * line c (L i) := by rw [hbalance]
      _ = (1 : ℝ) / 3 * ∑ i, line c (L i) := by rw [mul_sum]
  have hselected (p : I × Bool) :
      (∑ j, w j * if p ∈ S j then 1 else 0) = (2 : ℝ) / 3 := by
    have hmem (j : J) : p ∈ S j ↔ (R (R p)).1 ∉ D j := by
      simp [S, triangleChoice, hports, hsymm]
    calc
      (∑ j, w j * if p ∈ S j then 1 else 0) =
          ∑ j, (w j - w j * if (R (R p)).1 ∈ D j then 1 else 0) := by
        apply sum_congr rfl
        intro j _
        by_cases hi : (R (R p)).1 ∈ D j <;> simp [hmem, hi]
      _ = (∑ j, w j) -
          ∑ j, w j * if (R (R p)).1 ∈ D j then 1 else 0 := sum_sub_distrib
      _ = (2 : ℝ) / 3 := by rw [hwsum, hbalance]; norm_num
  have hcap :
      (∑ j : J, w j * ∑ p ∈ S j, c (link p).1 (link p).2) =
        ((2 : ℝ) / 3) * portSum r L R c := by
    calc
      (∑ j : J, w j * ∑ p ∈ S j, c (link p).1 (link p).2) =
          ∑ j : J, ∑ p, w j * if p ∈ S j then c (link p).1 (link p).2 else 0 := by
        apply sum_congr rfl
        intro j _
        rw [mul_sum]
        calc
          (∑ p ∈ S j, w j * c (link p).1 (link p).2) =
              ∑ p, if p ∈ S j then w j * c (link p).1 (link p).2 else 0 := by
            rw [← sum_filter]
            congr 1
            ext p
            simp
          _ = _ := by
            apply sum_congr rfl
            intro p _
            by_cases hp : p ∈ S j <;> simp [hp]
      _ = ∑ p, ∑ j : J, w j * if p ∈ S j then c (link p).1 (link p).2 else 0 := sum_comm
      _ = ∑ p, ((2 : ℝ) / 3) * c (link p).1 (link p).2 := by
        apply sum_congr rfl
        intro p _
        calc
          (∑ j : J, w j * if p ∈ S j then c (link p).1 (link p).2 else 0) =
              (∑ j, w j * if p ∈ S j then 1 else 0) *
                c (link p).1 (link p).2 := by
            rw [sum_mul]
            apply sum_congr rfl
            intro j _
            by_cases hp : p ∈ S j <;> simp [hp]
          _ = ((2 : ℝ) / 3) * c (link p).1 (link p).2 := by rw [hselected]
      _ = ((2 : ℝ) / 3) * portSum r L R c := by
        unfold portSum
        rw [mul_sum]
  simp only [mul_add, sum_add_distrib] at hsum
  rw [hbase, hline, hcap] at hsum
  linarith

/-- Balanced choices in the cap triangles give a fixed family of tours. -/
theorem triangle_cover_tours
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p)
    (k : ℕ) (hk : 0 < k) (hJ : Fintype.card J = 3 * k)
    (D : J → Finset I)
    (hD : ∀ j p,
      (if p.1 ∈ D j then 1 else 0) +
        (if (R p).1 ∈ D j then 1 else 0) +
        (if (R (R p)).1 ∈ D j then 1 else 0) = (1 : ℕ))
    (hbalance : ∀ i, (univ.filter fun j : J ↦ i ∈ D j).card = k) :
    ∃ l : J → List V, (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        (∀ a, c a a = 0) → (∀ a b d, c a d ≤ c a b + c b d) →
        (∑ j, pathCost c r (l j) r) ≤
          4 * (k : ℝ) * ((∑ i, line c (L i)) + portSum r L R c / 2) := by
  let w : J → ℝ := fun _ ↦ 1 / (3 * (k : ℝ))
  have hw (j : J) : 0 ≤ w j := by
    dsimp [w]
    positivity
  have hwsum : ∑ j, w j = 1 := by
    simp only [w, sum_const, card_univ, nsmul_eq_mul, hJ, Nat.cast_mul,
      Nat.cast_ofNat]
    field_simp
  have hwbalance (i : I) :
      (∑ j, w j * if i ∈ D j then 1 else 0) = (1 : ℝ) / 3 := by
    simp only [w, ← mul_sum, sum_boole, hbalance]
    field_simp
    ring
  obtain ⟨l, hl, hb⟩ := triangle_weighted_tours r L hcover hL R hR h4 htri
    w hw hwsum D hD hwbalance
  refine ⟨l, hl, fun c hc h0 ht ↦ ?_⟩
  have h := hb c hc h0 ht
  simp only [w, ← mul_sum] at h
  rw [one_div, inv_mul_le_iff₀ (by positivity)] at h
  linarith only [h]

#print axioms RailBridge.triangle_weighted_tours
#print axioms RailBridge.triangle_cover_tours

end

end RailBridge
