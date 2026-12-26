import RootMeans
import TriangleUniformPorts

/-!
# The law at each child of a triangle block

A change of all choices pairs each pattern with its complement.
The two cross divisions need equal counts over the whole matching cover.
Separation gives equal counts in each matching.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
  {R : Equiv.Perm (I × Bool)} {k : ℕ} {D : Fin (3*k) → Finset I}

omit [Fintype I] in
/-- Only the two incidences at each end of a label enter this test. -/
theorem root_pair {d : Finset I} (htri : ∀ p, R (R (R p)) = p)
    (hd : Matching R d) (r : I) (s : Fin 3) (o : I → Bool) (p : I × Bool) :
    (rootBit R d r s o p ≠ rootBit R d r s o (R (R p))) ↔ p.1 ∉ d := by
  unfold rootBit
  rw [mark_rotate_two htri hd]
  exact (show ∀ a b c : Bool, ((a ^^ c) ≠ (b ^^ c)) ↔ a ≠ b from by decide) _ _ _ |>.trans
    (odd_pair htri hd _ p)

/-- Cancellation across matchings suffices for the uniform law at a child. -/
theorem root_child_law (hk : 0 < k) (htri : ∀ p, R (R (R p)) = p)
    (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (r : I) (s : Fin 3) (i : I) (hi : i ≠ r)
    (φ : Fin (3*k) × (I → Bool) → I → Bool)
    (hc : ∀ x, φ (x.1, fun a => !x.2 a) = fun a => !φ x a)
    (hsign : ∑ x, crossSign (D x.1) i (rootBit R (D x.1) r s (φ x) (i,false))
      (rootBit R (D x.1) r s (φ x) (i,true)) = 0) :
    ∃ t : Fin (3*k) × (I → Bool) → Pattern,
      Projects law t (corner 0) ∧
        ∀ x q, parity (t x) q = rootPorts R (D x.1) r s (φ x) i q := by
  refine balanced_ports hk hfreq i (fun x => rootPorts R (D x.1) r s (φ x) i)
    ?_ ?_ (fun x => not_iff_not.mp (root_pair htri (hd x.1) r s (φ x) (i,false))) ?_ hsign
  · intro x
    exact propext ((root_pair htri (hd x.1) r s (φ x) (i,false)).trans
      (root_pair htri (hd x.1) r s (φ x) (i,true)).symm)
  · intro x
    by_cases hm : i ∈ D x.1
    · refine ⟨2, ?_⟩
      change rootBit R (D x.1) r s (φ x) (i,false) ≠ rootBit R (D x.1) r s (φ x) (i,true)
      rw [rootBit,rootBit,odd_marked (hd x.1) _ hm,odd_marked (hd x.1) _ hm]
      cases shift R (D x.1) r s (φ x) i <;> simp [mark,hm,hi]
    · exact ⟨1, (root_pair htri (hd x.1) r s (φ x) (i,false)).mpr hm⟩
  · intro j o q
    have h := hc (j,o)
    dsimp only at h
    fin_cases q <;> simp [rootPorts,h,root_compl]

omit [Fintype I] in
/-- A bit outside the two active root marks can change freely. -/
theorem shift_flip_free {d : Finset I} {r a : I} {s : Fin 3}
    (ha : s ≠ 0 → r ∉ d → ∀ b, a ≠ (mark R d (r,b)).1)
    (o : I → Bool) :
    shift R d r s (flipAt a o) = flipAt a (shift R d r s o) := by
  funext z
  by_cases h : s ≠ 0 ∧ r ∉ d
  · have hb := ha h.1 h.2
    by_cases hz : z = (mark R d (r,true)).1
    · subst z
      rw [flipAt_ne (hb true).symm]
      simp [shift, h.1, h.2, odd_flip_ne o (r,false) (hb false)]
    · simp [shift,hz,flipAt]
  · simp [shift, ← and_assoc, h, flipAt]

/-- A free change at one end gives cancellation for this matching. -/
theorem separate_sign {d : Finset I} (hd : Matching R d)
    (r : I) (s : Fin 3) (i : I)
    (hdist : i ∉ d → (mark R d (i,false)).1 ≠ (mark R d (i,true)).1)
    (hsep : s ≠ 0 → r ∉ d → i ∉ d → separate R d r i) :
    ∑ o, crossSign d i (rootBit R d r s o (i,false)) (rootBit R d r s o (i,true)) = 0 := by
  by_cases hi : i ∈ d
  · simp [crossSign,hi]
  obtain ⟨b,hb⟩ : ∃ b : Bool, s ≠ 0 → r ∉ d →
      ∀ c, (mark R d (i,b)).1 ≠ (mark R d (r,c)).1 := by
    by_cases h : s ≠ 0 ∧ r ∉ d
    · obtain ⟨b,hb⟩ := hsep h.1 h.2 hi
      exact ⟨b, fun _ _ => hb⟩
    exact ⟨false, fun hs hr => (h ⟨hs, hr⟩).elim⟩
  refine flip_zero (mark R d (i,b)).1 _ fun o => ?_
  have hflip := shift_flip_free hb o
  simp only [rootBit,hflip,crossSign,hi,↓reduceIte]
  have he : ∀ a b c d : Bool,
      (if (!a ^^ c) = (b ^^ d) then (1 : ℝ) else -1) =
      -(if (a ^^ c) = (b ^^ d) then 1 else -1) := by
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> simp
  cases b
  · rw [odd_flip_mark hd, odd_flip_ne _ _ (hdist hi)]
    exact he ..
  · rw [odd_flip_mark hd, odd_flip_ne _ _ (hdist hi).symm]
    simpa only [eq_comm] using he (oddBit R d (shift R d r s o) (i,true))
      (oddBit R d (shift R d r s o) (i,false))
      (decide (s ≠ 0 ∧ mark R d (i,true) = (r,true)))
      (decide (s ≠ 0 ∧ mark R d (i,false) = (r,true)))

/-- At one end of a label, the two possible other labels in its triangle. -/
def near (R : Equiv.Perm (I × Bool)) (p : I × Bool) (b : Bool) : I :=
  if b then (R (R p)).1 else (R p).1

omit [Fintype I] in
/-- In the matching cover, both opposite combinations occur equally often. -/
theorem opposite_count (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k) (i : I) (a b : Bool) :
    (univ.filter fun j => near R (i,false) a ∈ D j ∧ near R (i,true) b ∈ D j).card =
    (univ.filter fun j => near R (i,false) (!a) ∈ D j ∧ near R (i,true) (!b) ∈ D j).card := by
  let A := near R (i,false) a
  let B := near R (i,true) b
  let C := near R (i,false) (!a)
  let E := near R (i,true) (!b)
  have he (j) :
      (if A ∈ D j ∧ B ∈ D j then 1 else 0) + 1 =
      (if C ∈ D j ∧ E ∈ D j then 1 else 0) + (if i ∈ D j then 1 else 0) +
        (if A ∈ D j then 1 else 0) + (if B ∈ D j then 1 else 0) := by
    have h (p : I × Bool) (c : Bool) :
        near R p (!c) ∈ D j ↔ p.1 ∉ D j ∧ near R p c ∉ D j := by
      rcases matching_cases (hd j) p with ht|ht|ht <;> cases c <;>
        simp [near,ht.1,ht.2.1,ht.2.2]
    have hC : C ∈ D j ↔ i ∉ D j ∧ A ∉ D j := h (i,false) a
    have hE : E ∈ D j ↔ i ∉ D j ∧ B ∉ D j := h (i,true) b
    by_cases hi : i ∈ D j
    · have hn (p : I × Bool) (c : Bool) (hp : p.1 ∈ D j) : near R p c ∉ D j := by
        have hg := h p (!c)
        simp [hp] at hg
        exact hg
      simp [hC,hE,hi,show A ∉ D j from hn (i,false) a hi,show B ∉ D j from hn (i,true) b hi]
    by_cases ha : A ∈ D j <;> by_cases hb : B ∈ D j <;> simp [hC,hE,ha,hb,hi]
  have h := sum_congr (s₁ := univ) rfl (fun j _ => he j)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    mul_one,sum_boole,Nat.cast_id,hfreq] at h
  change (univ.filter fun j => A ∈ D j ∧ B ∈ D j).card =
    (univ.filter fun j => C ∈ D j ∧ E ∈ D j).card
  omega

omit [Fintype I] in
/-- A fixed bias on one pair cancels the opposite bias on its complementary pair. -/
theorem opposite_cancel (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (i : I) (a b : Bool) (w : ℝ) (f : Fin (3*k) → ℝ)
    (hf : ∀ j, f j =
      (if near R (i,false) a ∈ D j ∧ near R (i,true) b ∈ D j then w else 0) -
      (if near R (i,false) (!a) ∈ D j ∧ near R (i,true) (!b) ∈ D j then w else 0)) :
    ∑ j, f j = 0 := by
  simp_rw [hf,sum_sub_distrib,← sum_filter,sum_const,opposite_count hd hfreq i a b,sub_self]

#print axioms opposite_count
#print axioms opposite_cancel

#print axioms root_child_law
#print axioms separate_sign

end
end CutParityLaw.Triangles
