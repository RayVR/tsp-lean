import DoubledProjection
import JoinPathRegion
import RailMatchingWalk

/-!
# Expand a split cover without a change of multiplier

Keep the complete path in each row. At even ports take the two
copies of each step. At odd ports take one copy. Each labelled
copy can meet its own upper bound.
-/

namespace RailBridge.Subdivision.Doubled

open Finset LineCore CutParityLaw

variable {I : Type} [Fintype I] {R : Equiv.Perm (I × Bool)} {n k : ℕ}

/-- A path with constant positive multiplicity has two contributions to
cut parity. The two tips supply them. -/
private theorem lift_cut (w : Copy I n → ℕ) (a : I → ℕ) (b : I × Bool → ℕ)
    (hs : ∀ i s, step w i s = a i) (hb : ∀ p, w (.inr p) = b p)
    (ha : ∀ i, 0 < a i) (he : ∀ p, Even (a p.1 + b p + b (R.symm p)))
    (hc : Connected (fun p : I × Bool => (p.1,(R p).1)) (univ.filter fun p => 0 < b p))
    (z : City I n → Bool) (hz : PathSubtour.Nonconstant z) :
    2 ≤ crossing (graph R n) w z ∧ Even (crossing (graph R n) w z) := by
  have hp : 0 < crossing (graph R n) w z := by
    by_contra! h
    rw [crossing_eq] at h
    simp only [hs,hb] at h
    obtain ⟨hl,hr⟩ := Nat.add_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    have const (i : I) : ∀ s t, z (i,s) = z (i,t) := by
      apply Join.path_connected n (fun s => z (i,s))
      intro s _
      have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hl i (mem_univ _)
      have ht := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hi s (mem_univ _)
      by_contra hne
      exact (ha i).ne' ((if_pos hne).symm.trans ht)
    obtain ⟨⟨i,s⟩,⟨j,t⟩,hne⟩ := hz
    apply hne
    refine (const i s 0).trans ((hc (fun l => z (l,0)) ?_ i j).trans (const j 0 t))
    intro p hmem
    have hpos := (mem_filter.mp hmem).2
    have hp := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hr p (mem_univ _)
    have ht : z (tip n p) = z (tip n (R p)) :=
      by_contra fun hne => hpos.ne' ((if_pos hne).symm.trans hp)
    exact (const p.1 0 _).trans (ht.trans (const _ _ _))
  suffices Even (crossing (graph R n) w z) by exact ⟨by rw [Nat.even_iff] at this; omega,this⟩
  let q (v : City I n) : ZMod 2 := if z v then 1 else 0
  let u (p) := q (tip n p)
  have hcast (v v' : City I n) (m : ℕ) :
      ((if z v ≠ z v' then m else 0 : ℕ) : ZMod 2) = m * (q v + q v') := by
    have htwo : (1 + 1 : ZMod 2) = 0 := by decide
    cases h : z v <;> cases h' : z v' <;> simp [q,h,h',htwo]
  have hpath : (∑ i, ∑ s : Fin n, (a i : ZMod 2) *
      (q (i,s.castSucc) + q (i,s.succ))) = ∑ p : I × Bool, (a p.1 : ZMod 2) * u p := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,Fintype.sum_bool,← mul_add,add_comm (u (i,true))]
    exact congrArg ((a i : ZMod 2) * ·) (Join.path_parity n (fun t => q (i,t)))
  have hcap : (∑ p, (b p : ZMod 2) * u (R p)) = ∑ p, (b (R.symm p) : ZMod 2) * u p := by
    rw [← Equiv.sum_comp R (fun p => (b (R.symm p) : ZMod 2) * u p)]
    simp
  apply ZMod.eq_zero_iff_even.mp
  rw [crossing_eq]
  simp only [hs,hb,Nat.cast_add,Nat.cast_sum,hcast]
  rw [hpath]
  change _ + (∑ p, (b p : ZMod 2) * (u p + u (R p))) = 0
  simp_rw [mul_add]
  rw [sum_add_distrib,hcap,← sum_add_distrib,← sum_add_distrib]
  refine sum_eq_zero fun p _ => ?_
  rw [← add_mul,← add_mul,← add_assoc,← Nat.cast_add,← Nat.cast_add,
    ZMod.eq_zero_iff_even.mpr (he p),zero_mul]

private theorem copies (S : Finset (Fin (3*k))) (hs : 2*k ≤ S.card) :
    ∃ d : Fin (3*k) → Bool → ℕ, (∀ j s, d j s ≤ 1) ∧ (∀ s, (∑ j, d j s) ≤ 2*k) ∧
      ∀ j, d j true + d j false = if j ∈ S then 1 else 2 := by
  obtain ⟨T,ht,htc⟩ := exists_subset_card_eq (show k ≤ S.card by omega)
  let F (s : Bool) := if s then T else S \ T
  have hF (s : Bool) : k ≤ (F s).card := by
    cases s <;> simp [F,card_sdiff ht,htc]
    omega
  refine ⟨fun j s => if j ∈ F s then 0 else 1,fun _ _ => by dsimp only; split <;> decide,
    fun s => ?_,fun j => ?_⟩
  · have h (j) : (if j ∈ F s then 0 else 1) + (if j ∈ F s then 1 else 0 : ℕ) = 1 := by
      split <;> decide
    have he := sum_congr (s₁ := univ) rfl (fun j _ => h j)
    rw [sum_add_distrib,sum_ite_mem,univ_inter,sum_const,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at he
    have := hF s
    dsimp only
    omega
  by_cases hj : j ∈ T
  · simp [F,hj,ht hj]
  by_cases h : j ∈ S <;> simp [F,hj,h]

/-- Each split cover without repeated edges gives a cover on each doubled
path graph with exactly the same number of rows. -/
theorem cover_of_simple [DecidableEq I] (hR : ∀ p, p.1 ≠ (R p).1)
    {f : Fin (3*k) → I × Bool → ℕ} (h : SimpleSplit R f) (n : ℕ) :
    SimpleCover (graph R n) k := by
  obtain ⟨he,ho,hc,hf,hb⟩ := h
  let S (i) := univ.filter fun j => Odd (∑ p ∈ side R (i,false), f j p)
  choose d hd hl hsum using fun i => copies (S i) (ho i)
  let w (j : Fin (3*k)) : Copy I n → ℕ :=
    Sum.elim (fun p => d p.1 j p.2.2) (f j)
  refine ⟨w,?_,?_,fun j => ?_⟩
  · rintro j (⟨i,t,s⟩ | p)
    · exact hd i j s
    exact hf j p
  · rintro (⟨i,t,s⟩ | p)
    · exact hl i s
    exact hb p
  let a (i) := if Odd (∑ p ∈ side R (i,false), f j p) then 1 else (2 : ℕ)
  have hs (i) (t : Fin n) : step (w j) i t = a i := by
    simpa only [S,mem_filter,mem_univ,true_and] using hsum i j
  exact lift_cut (w j) a (f j) hs (fun _ => rfl)
    (fun _ => by unfold a; split <;> decide) (traversal_even hR (he j)) (hc j)

theorem cover_iff_simple [DecidableEq I] (hR : ∀ p, p.1 ≠ (R p).1) (hn : k < n) :
    SimpleCover (graph R n) k ↔ ∃ f : Fin (3*k) → I × Bool → ℕ, SimpleSplit R f :=
  ⟨simple_of_cover hR hn,fun ⟨_,h⟩ => cover_of_simple hR h n⟩

#print axioms cover_of_simple
#print axioms cover_iff_simple

end RailBridge.Subdivision.Doubled
