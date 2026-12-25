import TripleRailLoads

/-!
# The cap edges of odd multiplicity connect the labels

For a cut of the labels, move each head tip of a used crossing edge to the
opposite side. Each such move costs at most two incidences. Double uses
would pay the full cost. The cut would then have no edge of the tour.
-/

namespace RailBridge.Subdivision.Triangles

open Finset

variable {I : Type} [Fintype I] {n : ℕ} {R : Equiv.Perm (I × Bool)}
    {s : I → Fin (n+2) → ℕ} {y : City I (n+2) → ℕ} {x : I × Bool → ℕ}

private theorem ends_price (R : Equiv.Perm (I × Bool)) (s : I → Fin (n+2) → ℕ)
    (y : City I (n+2) → ℕ) (x : I × Bool → ℕ) (c : City I (n+2) → City I (n+2) → ℕ)
    (hs : ∀ u v, c u v = c v u) :
    rowPrice R s y x c = (∑ i, ∑ t, s i t * c (i,t.castSucc) (i,t.succ)) +
      (∑ i, ∑ t : Fin (n+1), y (i,t.castSucc.succ) * c (i,t.castSucc.castSucc) (i,t.succ.succ)) +
      ∑ p, (x p * c (tip _ p) (tip _ (R p)) +
        y (tip _ p) * c (inner n p) (tip _ (R p))) := by
  have he (i : I) :
      (∑ t, y (i,t) * c (rise R (i,t)) (fall R (i,t))) =
        (∑ t : Fin (n+1), y (i,t.castSucc.succ) * c (i,t.castSucc.castSucc) (i,t.succ.succ)) +
        ∑ b : Bool, y (tip _ (i,b)) * c (inner n (i,b)) (tip _ (R (i,b))) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc,Fintype.sum_bool]
    have hmid (t : Fin (n+1)) :
        c (rise R (i,t.castSucc.succ)) (fall R (i,t.castSucc.succ)) =
          c (i,t.castSucc.castSucc) (i,t.succ.succ) := by
      rw [show fall R (i,t.castSucc.succ) = (i,t.castSucc.castSucc) from
        by simp [fall],Fin.succ_castSucc]
      simp only [rise,Fin.lastCases_castSucc,hs (i,t.succ.succ)]
    have h0 : rise R (i,(0 : Fin (n+3))) = inner n (i,false) := by
      change rise R (i,Fin.castSucc (0 : Fin (n+2))) = _
      rw [rise,Fin.lastCases_castSucc]
      rfl
    have hend : rise R (i,(Fin.last (n+1)).succ) = tip _ (R (i,true)) := by simp [rise]
    simp only [hmid,h0,hend]
    simp only [fall,Fin.cases_succ,Fin.cases_zero]
    rw [hs (tip _ (R (i,true)))]
    simp only [tip,inner,if_true,Bool.false_eq_true,if_false,Fin.succ_last]
    ac_rfl
  simp only [rowPrice,Fintype.sum_prod_type,he,sum_add_distrib]
  ac_rfl

/-- A connected degree-two row remains connected on the labels after all
even cap counts are removed. Each path must have an interior city. -/
theorem odd_caps_connected
    (hd : ∀ p : City I (n+2) → ℕ, rowPrice R s y x (fun u v => p u + p v) = 2 * ∑ v, p v)
    (hc : ∀ g : City I (n+2) → Bool, PathSubtour.Nonconstant g →
      2 ≤ rowPrice R s y x (cutPrice g)) :
    Connected (fun p : I × Bool => (p.1,(R p).1))
      (univ.filter fun p => 0 < (x p + y (tip _ p)) % 2) := by
  classical
  intro g hg i j
  by_contra hne
  let C := univ.filter fun p => g p.1 ≠ g (R p).1 ∧ 0 < x p + y (tip _ p)
  let S := C.image fun p => tip (n+2) (R p)
  let a (v : City I (n+2)) : ℕ := if v ∈ S then 1 else 0
  let z (v : City I (n+2)) := if v ∈ S then !(g v.1) else g v.1
  have hi (i : I) : z (i, (0 : Fin (n+2)).succ) = g i := by
    have hno : (i, (0 : Fin (n+2)).succ) ∉ S := by
      intro ht
      obtain ⟨p,_,hp⟩ := mem_image.mp ht
      have hval := congrArg (fun v : City I (n+2) => v.2.val) hp
      cases b : (R p).2 <;> simp [tip,b] at hval
    exact if_neg hno
  have hz := hc z ⟨(i, (0 : Fin (n+2)).succ),(j, (0 : Fin (n+2)).succ),
    by rw [hi,hi]; exact hne⟩
  have hsame (u v : City I (n+2)) (h : g u.1 = g v.1) :
      cutPrice z u v ≤ a u + a v := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [cutPrice,a,z,hu,hv,h]
  have hdiff (u v : City I (n+2)) (h : g u.1 ≠ g v.1) (hv : v ∈ S) :
      cutPrice z u v + 1 ≤ a u + a v := by
    by_cases hu : u ∈ S <;> cases h1 : g u.1 <;> cases h2 : g v.1 <;>
      simp [cutPrice,a,z,hu,hv,h1,h2] at h ⊢
  let d := fun u v => a u + a v
  have hp (p : I × Bool) :
      (x p * cutPrice z (tip _ p) (tip _ (R p)) +
        y (tip _ p) * cutPrice z (inner n p) (tip _ (R p))) +
          (if p ∈ C then 2 else 0) ≤
      x p * d (tip _ p) (tip _ (R p)) + y (tip _ p) * d (inner n p) (tip _ (R p)) := by
    by_cases he : g p.1 = g (R p).1
    · rw [if_neg (show p ∉ C by simp [C,he]),add_zero]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (hsame _ _ he))
        (Nat.mul_le_mul_left _ (hsame _ _ he))
    by_cases hpos : 0 < x p + y (tip _ p)
    · have hmem : p ∈ C := mem_filter.mpr ⟨mem_univ _,he,hpos⟩
      have hv : tip (n+2) (R p) ∈ S := mem_image_of_mem _ hmem
      have htwo : 2 ≤ x p + y (tip _ p) := by
        by_contra! h
        have hone : x p + y (tip _ p) = 1 := by omega
        exact he (hg p (mem_filter.mpr ⟨mem_univ _,by rw [hone]; decide⟩))
      have h₁ := Nat.mul_le_mul_left (x p) (hdiff (tip _ p) (tip _ (R p)) he hv)
      have h₂ := Nat.mul_le_mul_left (y (tip _ p)) (hdiff (inner n p) (tip _ (R p)) he hv)
      rw [mul_add,mul_one] at h₁ h₂
      rw [if_pos hmem]
      unfold d
      omega
    have hx : x p = 0 := by omega
    have hy : y (tip _ p) = 0 := by omega
    simp [C,hx,hy]
  have hsum : rowPrice R s y x (cutPrice z) + 2 * C.card ≤ rowPrice R s y x d := by
    have hsym : ∀ u v, cutPrice z u v = cutPrice z v u := by
      intro u v
      exact if_congr ne_comm rfl rfl
    rw [ends_price _ _ _ _ _ hsym,ends_price _ _ _ _ d (fun _ _ => add_comm _ _),
      add_assoc _ _ (2 * C.card)]
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
    · exact sum_le_sum fun i _ => sum_le_sum fun t _ => Nat.mul_le_mul_left _ (hsame _ _ rfl)
    · exact sum_le_sum fun i _ => sum_le_sum fun t _ => Nat.mul_le_mul_left _ (hsame _ _ rfl)
    · have h := sum_le_sum (s := univ) fun p _ => hp p
      simpa only [sum_add_distrib,sum_ite_mem,univ_inter,sum_const,smul_eq_mul,mul_comm 2] using h
  have hcard : ∑ u, a u = S.card := by simp [a]
  have hs := show S.card ≤ C.card from card_image_le
  unfold d at hsum
  rw [hd,hcard] at hsum
  omega

#print axioms odd_caps_connected

end RailBridge.Subdivision.Triangles
