import FixedMetrics
import TriangleCoverTours

/-!
# An equal number of tours and perfect matchings

For long rails the two conditions are equivalent.
One gives 3k tours of equal weight that meet the bound for all metrics.
The other gives 3k perfect matchings that cover each edge k times.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

open FractionalCuts TSPRealTours

def Cover (R : Equiv.Perm (I × Bool)) (k : ℕ) : Prop :=
  ∃ D : Fin (3 * k) → Finset I, (∀ j, Matching R (D j)) ∧
    ∀ i, (univ.filter fun j => i ∈ D j).card = k

def EqualTours {V : Type} [Fintype V] (r : V) (x : V → V → ℝ) (k : ℕ) : Prop :=
  ∃ l : Fin (3 * k) → List V, Fixed r x l (fun _ => 1 / (3 * (k : ℝ)))

variable {R : Equiv.Perm (I × Bool)}
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) (hs : Simple R)

variable {r : City I n} {x : City I n → City I n → ℝ} {k : ℕ}

omit [DecidableEq I] in
private theorem count_cap (hk : 0 < k) (hn : (8 * Fintype.card I + 2) * k + 3 ≤ n)
    (S : Finset (Fin (3 * k)))
    (h : 3 * ((n : ℝ) - 2) * (∑ j, (1 / (3 * (k : ℝ))) * if j ∈ S then 1 else 0) ≤
      n + 8 * Fintype.card I) : S.card ≤ k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter] at h
  field_simp at h
  rw [div_le_iff₀ (by positivity)] at h
  by_contra! he
  have ha : 0 < (n : ℝ) - 2 := by
    have : 2 < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
    linarith
  have hb : (k : ℝ) + 1 ≤ S.card := by exact_mod_cast he
  have hc : (8 * (Fintype.card I : ℝ) + 2) * k + 3 ≤ n := by exact_mod_cast hn
  nlinarith only [h, hc, mul_le_mul_of_nonneg_left hb ha.le]

include hR h4 htri hs in
theorem EqualTours.cover {V : Type} [Fintype V] {r : V} {x : V → V → ℝ}
    (ht : EqualTours r x k) (hv : RailProjection n R x)
    (hk : 0 < k) (hn : (8 * Fintype.card I + 2) * k + 3 ≤ n) : Cover R k := by
  obtain ⟨l, hl⟩ := ht
  have hn' : 8 * Fintype.card I + 4 ≤ n := by
    have he := Nat.mul_le_mul_left (8 * Fintype.card I + 2) hk
    omega
  obtain ⟨D, hd, hu⟩ := Fixed.matchings hR h4 htri hs hl hv hn'
  refine ⟨D, hd, cover_exact (Fintype.card_fin _) D hd ?_⟩
  intro i
  apply count_cap hk hn
  simpa using hu i

include hR h4 htri in
theorem Cover.tours (hd : Cover R k) (hv : Value r R x)
    (hk : 0 < k) (hn : 1 ≤ n) : EqualTours r x k := by
  obtain ⟨D, hm, hb⟩ := hd
  have hL (i : I) : 2 ≤ (rails n i).length := by simp; omega
  haveI : Nonempty I := ⟨r.1⟩
  haveI : Nontrivial (Fin (n + 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  obtain ⟨l, hl, he⟩ := triangle_cover_tours r (rails n) (rails_cover n) hL R hR h4 htri k hk
    (Fintype.card_fin (3 * k)) D hm hb
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨l, hl, fun _ => by positivity, ?_, ?_⟩
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  intro c hc hz ht
  have hh := he c hc hz ht
  rw [hv c hc, ← mul_sum, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith only [hh]

include hR h4 htri hs in
theorem equal_tours_iff (hv : Value r R x) (hk : 0 < k)
    (hn : (8 * Fintype.card I + 2) * k + 3 ≤ n) :
    EqualTours r x k ↔ Cover R k :=
  ⟨fun h => EqualTours.cover hR h4 htri hs h hv.projection hk hn,
    fun h => Cover.tours hR h4 htri h hv hk (by omega)⟩

#print axioms equal_tours_iff

end
end RailBridge.Subdivision
