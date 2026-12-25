import ExchangeCapacity

/-!
# Exact totals for one path

Each surplus pair of unmarked rows needs one exchange at each position.
A merger needs one more exchange at position zero. Their price changes
cancel the full discrepancy for all symmetric costs.
-/

namespace RailBridge.Subdivision.Triangles

open Finset

variable {I : Type} {n k : ℕ} {R : Equiv.Perm (I × Bool)}

/-- Add the changes at all positions, with the two cap edges at the ends. -/
theorem shift_sum (R : Equiv.Perm (I × Bool)) (c : City I (n+2) → City I (n+2) → ℝ)
    (hs : ∀ u v, c u v = c v u) (i : I) :
    (∑ a ∈ range (n+2), shift R c i a) =
      2 * skips c i - 2 * steps c i +
      ∑ b : Bool, (c (inner n (i,b)) (tip _ (R (i,b))) +
        c (tip _ (i,b)) (inner n (i,b)) - c (tip _ (i,b)) (tip _ (R (i,b)))) := by
  have h₀ := sum_range_sub (leg R c i) (n+2)
  have h₁ := sum_range_sub (fun a => leg R c i (a+1)) (n+2)
  rw [sum_sub_distrib,sum_legs] at h₀ h₁
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := ends_cost R c hs i
  rw [Fintype.sum_bool]
  simp only [shift,sum_sub_distrib,sum_add_distrib]
  rw [sum_range_succ' (jump R c i),sum_range_succ (fun j => jump R c i (j+1)) (n+1),
    sum_jumps]
  rw [ha,hd] at h₀
  rw [hc,hb] at h₁
  rw [he,hf]
  linarith

theorem CapRow.total (d : Fin (3*k) → CapRow R) (i : I) {t : ℕ}
    (hu : ∑ j, (d j).u i = 2*k + 2*t) (hx : ∀ b, ∑ j, (d j).x (i,b) = k+t)
    (hy : ∀ b, (∑ j, (d j).y (i,b)) + t = k)
    (c : City I (n+2) → City I (n+2) → ℝ) (hs : ∀ u v, c u v = c v u) :
    (∑ j, (d j).price c i) + t * (∑ a ∈ range (n+2), shift R c i a) =
      k * (2 * steps c i + skips c i + ∑ b : Bool, (c (tip _ (i,b)) (tip _ (R (i,b))) +
        c (inner n (i,b)) (tip _ (R (i,b))))) := by
  have hy' (b) : (∑ j, ((d j).y (i,b) : ℝ)) = (k : ℝ) - t := by
    apply eq_sub_of_add_eq
    exact_mod_cast hy b
  have hu' : (∑ j, ((d j).u i : ℝ)) = 2*k + 2*t := by exact_mod_cast hu
  have hx' (b) : (∑ j, ((d j).x (i,b) : ℝ)) = (k : ℝ) + t := by exact_mod_cast hx b
  rw [shift_sum R c hs]
  simp only [fun j => (d j).price_eq c hs i,Fintype.sum_bool,sum_add_distrib,← sum_mul,
    sum_sub_distrib,hu',hx',hy',sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- Choose a subset of the reserved rows at position zero. Use all other
positions at their prescribed frequencies. -/
theorem trim_reserve {J : Type} [Fintype J] (S : J → Finset ℕ) (t : ℕ → ℕ) {m : ℕ} (F : Finset J)
    (hf : F.card ≤ m) (hs : ∀ j, ∀ a ∈ S j, a < n+2)
    (hcnt : ∀ a < n+2, (univ.filter fun j => a ∈ S j).card = t a + if a = 0 then m else 0) :
    ∃ B : J → Finset ℕ, (∀ j, B j ⊆ S j) ∧
      ∀ w : ℕ → ℝ, (∑ j, ∑ a ∈ B j, w a) =
        (∑ a ∈ range (n+2), (t a : ℝ) * w a) + F.card * w 0 := by
  classical
  have hle : t 0 + F.card ≤ (univ.filter fun j => 0 ∈ S j).card := by
    rw [hcnt _ (by omega),if_pos rfl]
    omega
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hle
  let B (j) := (S j).filter fun a => a ≠ 0 ∨ j ∈ T
  have he (a) (ha : a < n+2) : (univ.filter fun j => a ∈ B j).card =
      t a + if a = 0 then F.card else 0 := by
    by_cases h0 : a = 0
    · subst a
      have h : (univ.filter fun j => 0 ∈ B j) = T := by
        ext j
        simp only [B,mem_filter,mem_univ,true_and,ne_eq,not_true_eq_false,false_or]
        exact and_iff_right_of_imp fun hj => (mem_filter.mp (hT hj)).2
      rw [h,ht,if_pos rfl]
    simpa [B,h0] using hcnt a ha
  refine ⟨B,fun _ => filter_subset _ _,fun w => ?_⟩
  have hrow (j) : ∑ a ∈ B j, w a = ∑ a ∈ range (n+2), if a ∈ B j then w a else 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr]
    exact fun a ha => mem_range.mpr (hs j a (mem_filter.mp ha).1)
  simp_rw [hrow]
  rw [sum_comm]
  have hw (a) (ha : a ∈ range (n+2)) :
      (∑ j, if a ∈ B j then w a else 0) = (t a : ℝ)*w a +
        if a = 0 then (F.card : ℝ)*w 0 else 0 := by
    rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,he a (mem_range.mp ha)]
    by_cases h0 : a = 0 <;> simp [h0,add_mul]
  rw [sum_congr rfl hw,sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr (by omega))]

#print axioms CapRow.total
#print axioms trim_reserve

end RailBridge.Subdivision.Triangles
