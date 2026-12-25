import RailTriples
import ParallelLoads

/-!
# Individual cap counts of a tour

Assign each use of an unordered pair to a path step, a shortcut or a direct
cap edge. The assignment keeps the degree and cut equations of each tour.
It also distinguishes the two direct edges on a cap of length two.
-/

namespace RailBridge.Subdivision.Triangles

open Finset FractionalCuts CutObjectives TourCertificate TSPRealTours

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- A cut contributes one for each edge across it. -/
def cutPrice (g : V → Bool) (u v : V) : ℕ := if g u ≠ g v then 1 else 0

private theorem labeled_tours {r : V} {k : ℕ} {m : V → V → V → ℕ}
    (hp : Packed r k (fun i j l => k * m i j l)) (hn : 3 ≤ Fintype.card V)
    (e : E → V × V) (hne : ∀ t, (e t).1 ≠ (e t).2) (B : E → ℕ)
    (hb : ∀ u v, (∑ l, m u v l) = ∑ t, B t * edgeUse u v (e t).1 (e t).2) :
    ∃ a : Fin (3*k) → E → ℕ,
      (∀ t, ∑ j, a j t = k * B t) ∧
      (∀ j (p : V → ℕ), (∑ t, a j t * (p (e t).1 + p (e t).2)) = 2 * ∑ v, p v) ∧
      ∀ j (g : V → Bool), PathSubtour.Nonconstant g →
        let z := ∑ t, a j t * cutPrice g (e t).1 (e t).2
        2 ≤ z ∧ Even z := by
  obtain ⟨l,hl,hc⟩ := hp
  let d := fun j u v => pathEdgeCount u v r (l j) r
  have ht (j) := tour_table hn (hl j)
  have hbudget (u v) : (∑ j, d j u v) =
      ∑ t, k * B t * edgeUse u v (e t).1 (e t).2 := by
    unfold d
    rw [hc,← mul_sum,hb,mul_sum]
    simp only [mul_assoc]
  obtain ⟨a,ha,hd⟩ := assign_pairs e hne (fun t => k * B t) d (fun j => (ht j).1)
    (fun u v => (hbudget u v).le)
  refine ⟨a,?_,?_,?_⟩
  · intro t
    have h := hbudget (e t).1 (e t).2
    simp_rw [hd] at h
    rw [sum_comm] at h
    simp only [← sum_mul] at h
    have ht' := (sum_eq_sum_iff_of_le (fun i _ => Nat.mul_le_mul_right
      (edgeUse (e t).1 (e t).2 (e i).1 (e i).2) (ha i))).mp h t (mem_univ _)
    simpa [edgeUse,hne t] using ht'
  · intro j p
    have h (x y : V) : (∑ u, ∑ v, edgeUse u v x y * p u) = p x + p y := by
      simp [edgeUse,add_mul,ite_and,sum_add_distrib,ite_mul]
    calc
      _ = ∑ u, ∑ v, d j u v * p u := by
        simp only [hd,sum_mul,← h,mul_sum,mul_assoc]
        rw [sum_comm (s := (univ : Finset E))]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        have hr (u) : ∑ v, d j u v = 2 := (ht j).2.1 u
        simp only [← sum_mul,hr,← mul_sum]
  · intro j g hg
    have h : 2 ≤ railCut (d j) g ∧ Even (railCut (d j) g) := (ht j).2.2 g hg
    rw [show d j = _ from funext fun u => funext (hd j u),
      railCut_edge_sum (fun t => (e t).1) (fun t => (e t).2)] at h
    simpa [cutPrice] using h

variable {I : Type} [Fintype I] {n k : ℕ} {R : Equiv.Perm (I × Bool)}

/-- The counts give the steps, the shortcut at each city and the direct cap edges. -/
def rowPrice (R : Equiv.Perm (I × Bool)) (s : I → Fin (n+2) → ℕ) (y : City I (n+2) → ℕ)
    (x : I × Bool → ℕ) (c : City I (n+2) → City I (n+2) → ℕ) : ℕ :=
  (∑ i, ∑ t, s i t * c (i,t.castSucc) (i,t.succ)) +
    ((∑ v, y v * c (rise R v) (fall R v)) + ∑ p, x p * c (tip _ p) (tip _ (R p)))

variable [DecidableEq I]

/-- Recover all three types of use from an exact packing of the projection. -/
theorem packing_loads (hR : ∀ p, p.1 ≠ (R p).1) {r : City I (n+2)}
    {U : City I (n+2) → City I (n+2) → City I (n+2) → ℝ}
    {m : City I (n+2) → City I (n+2) → City I (n+2) → ℕ}
    (hu : TripleWeights U) (hi : ∀ i j l, 3 * U i j l = m i j l)
    (ho : ∀ c, (∀ i j, c i j = c j i) →
      3 * objective c (used U) = (∑ i, (2 * steps c i + skips c i)) +
        ∑ p, (c (tip _ p) (tip _ (R p)) + c (inner n p) (tip _ (R p))))
    (hp : Packed r k (fun i j l => k * m i j l)) :
    ∃ (s : Fin (3*k) → I → Fin (n+2) → ℕ) (y : Fin (3*k) → City I (n+2) → ℕ)
        (x : Fin (3*k) → I × Bool → ℕ),
      (∀ i t, (∑ j, s j i t) = 2*k) ∧ (∀ v, (∑ j, y j v) = k) ∧
      (∀ p, (∑ j, x j p) = k) ∧
      (∀ j (p : City I (n+2) → ℕ),
        rowPrice R (s j) (y j) (x j) (fun u v => p u + p v) = 2 * ∑ v, p v) ∧
      ∀ j (g : City I (n+2) → Bool), PathSubtour.Nonconstant g →
        let z := rowPrice R (s j) (y j) (x j) (cutPrice g)
        2 ≤ z ∧ Even z := by
  let A := (I × Fin (n+2)) ⊕ City I (n+2) ⊕ (I × Bool)
  let e : A → City I (n+2) × City I (n+2) := Sum.elim
    (fun a => ((a.1,a.2.castSucc),(a.1,a.2.succ))) (Sum.elim
      (fun v => (rise R v, fall R v)) (fun p => (tip _ p, tip _ (R p))))
  let B : A → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)
  have hne : ∀ t, (e t).1 ≠ (e t).2 := by
    rintro (⟨i,t⟩ | (v | p))
    · simp [e,Fin.ext_iff]
    · exact (rise_fall_distinct hR v).2.2
    · exact fun he => hR p (congrArg (fun v : City I (n+2) => v.1) he)
  have hb (u v) : (∑ l, m u v l) = ∑ t, B t * edgeUse u v (e t).1 (e t).2 := by
    apply Nat.cast_injective (R := ℝ)
    simp only [Nat.cast_sum,← hi,← mul_sum]
    change 3 * used U u v = _
    rw [← objective_edge_value hu.symmetric,ho _ (edgeInd_symm u v)]
    have h := shortcut_cost (n := n) R _ (edgeInd_symm u v)
    simp only [A,Fintype.sum_sum_type,Nat.cast_mul,edgeUse_cast_real,e,B,Sum.elim_inl,Sum.elim_inr,
      Nat.cast_ofNat,Nat.cast_one,one_mul,h,sum_add_distrib,steps,← mul_sum]
    rw [Fintype.sum_prod_type (fun a : I × Fin (n+2) =>
      edgeInd u v (a.1,a.2.castSucc) (a.1,a.2.succ))]
    ring
  obtain ⟨a,ha,hd,hc⟩ := labeled_tours hp (rail_card r (by omega)) e hne B hb
  refine ⟨fun j i t => a j (.inl (i,t)),fun j v => a j (.inr (.inl v)),
    fun j p => a j (.inr (.inr p)),?_,?_,?_,?_,?_⟩
  · exact fun i t => by simpa [B,mul_comm] using ha (.inl (i,t))
  · exact fun v => by simpa [B] using ha (.inr (.inl v))
  · exact fun p => by simpa [B] using ha (.inr (.inr p))
  · intro j p
    simpa only [rowPrice,A,Fintype.sum_sum_type,Fintype.sum_prod_type,e,
      Sum.elim_inl,Sum.elim_inr] using hd j p
  · intro j g hg
    simpa only [rowPrice,A,Fintype.sum_sum_type,Fintype.sum_prod_type,e,
      Sum.elim_inl,Sum.elim_inr] using hc j g hg

end RailBridge.Subdivision.Triangles
