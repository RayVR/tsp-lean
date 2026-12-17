import SignTail

/-!
# Separated sign codes

This file shows how a tail bound gives sign vectors with small inner products.
-/

namespace SparseEmbedding

private def bitSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma bitSign_eq_one_or_neg_one (b : Bool) : bitSign b = 1 ∨ bitSign b = -1 := by
  cases b <;> simp [bitSign]

private noncomputable def flipEquiv {d : ℕ} (x : Fin d → ℝ) :
    (Fin d → Bool) ≃ (Fin d → Bool) :=
  open Classical in
  { toFun := fun z j => if x j = 1 then z j else !(z j)
    invFun := fun z j => if x j = 1 then z j else !(z j)
    left_inv := fun z => by
      funext j
      dsimp only
      split_ifs <;> simp
    right_inv := fun z => by
      funext j
      dsimp only
      split_ifs <;> simp }

private lemma mul_bitSign_eq_bitSign_flip {d : ℕ} {x : Fin d → ℝ}
    (hx : ∀ j, x j = 1 ∨ x j = -1) (z : Fin d → Bool) (j : Fin d) :
    x j * bitSign (z j) = bitSign (flipEquiv x z j) := by
  classical
  change x j * bitSign (z j) = bitSign (if x j = 1 then z j else !(z j))
  rcases hx j with h1 | hneg
  · rw [h1]
    cases z j <;> simp [bitSign]
  · rw [hneg]
    cases z j <;> norm_num [bitSign]

private lemma bad_count_le {d : ℕ} {ε : ℝ} {x : Fin d → ℝ}
    (hx : ∀ j, x j = 1 ∨ x j = -1)
    (htail : ∑ w : Fin d → Bool,
      (if ε * d ≤ |∑ j : Fin d, (if w j then (1:ℝ) else -1)| then (1:ℝ) else 0) ≤
      (2:ℝ)^d * (2 * Real.exp (-(ε^2 * d)/2))) :
    ∑ z : Fin d → Bool,
      (if ε * d ≤ |∑ j : Fin d, x j * bitSign (z j)| then (1:ℝ) else 0) ≤
      (2:ℝ)^d * (2 * Real.exp (-(ε^2 * d)/2)) := by
  have heq :
      ∑ z : Fin d → Bool,
        (if ε * d ≤ |∑ j : Fin d, x j * bitSign (z j)| then (1:ℝ) else 0) =
      ∑ w : Fin d → Bool,
        (if ε * d ≤ |∑ j : Fin d, (if w j then (1:ℝ) else -1)| then (1:ℝ) else 0) := by
    refine Fintype.sum_equiv (flipEquiv x) _ _ ?_
    intro z
    have hsum :
        ∑ j : Fin d, x j * bitSign (z j) =
        ∑ j : Fin d, (if flipEquiv x z j then (1:ℝ) else -1) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      exact mul_bitSign_eq_bitSign_flip hx z j
    rw [hsum]
  rw [heq]
  exact htail

private lemma exists_good_next {m d : ℕ} {ε : ℝ} {w : Fin m → Fin d → ℝ}
    (hw : ∀ u j, w u j = 1 ∨ w u j = -1)
    (htail : ∑ z : Fin d → Bool,
      (if ε * d ≤ |∑ j : Fin d, (if z j then (1:ℝ) else -1)| then (1:ℝ) else 0) ≤
      (2:ℝ)^d * (2 * Real.exp (-(ε^2 * d)/2)))
    (hm : (m : ℝ) * (2 * Real.exp (-(ε^2 * d)/2)) < 1) :
    ∃ z : Fin d → Bool, ∀ u : Fin m, |∑ j : Fin d, w u j * bitSign (z j)| ≤ ε * d := by
  let bad : (Fin d → Bool) → ℝ := fun z =>
    ∑ u : Fin m, (if ε * d ≤ |∑ j : Fin d, w u j * bitSign (z j)| then (1:ℝ) else 0)
  have hsum_lt : ∑ z : Fin d → Bool, bad z < ∑ _z : Fin d → Bool, (1:ℝ) := by
    have hcard : ∑ _z : Fin d → Bool, (1:ℝ) = (2:ℝ)^d := by
      simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hswap :
        ∑ z : Fin d → Bool, bad z =
        ∑ u : Fin m, ∑ z : Fin d → Bool,
          (if ε * d ≤ |∑ j : Fin d, w u j * bitSign (z j)| then (1:ℝ) else 0) := by
      simp only [bad]
      exact Finset.sum_comm
    have hbound :
        ∑ z : Fin d → Bool, bad z ≤
        (m : ℝ) * ((2:ℝ)^d * (2 * Real.exp (-(ε^2 * d)/2))) := by
      rw [hswap]
      calc
        ∑ u : Fin m, ∑ z : Fin d → Bool,
            (if ε * d ≤ |∑ j : Fin d, w u j * bitSign (z j)| then (1:ℝ) else 0)
            ≤ ∑ _u : Fin m, ((2:ℝ)^d * (2 * Real.exp (-(ε^2 * d)/2))) := by
          refine Finset.sum_le_sum ?_
          intro u _
          exact bad_count_le (hw u) htail
        _ = (m : ℝ) * ((2:ℝ)^d * (2 * Real.exp (-(ε^2 * d)/2))) := by
          simp
    have hlt :
        (m : ℝ) * ((2:ℝ)^d * (2 * Real.exp (-(ε^2 * d)/2))) < (2:ℝ)^d := by
      have hpow : (0 : ℝ) < (2:ℝ)^d := by positivity
      calc
        (m : ℝ) * ((2:ℝ)^d * (2 * Real.exp (-(ε^2 * d)/2)))
            = (2:ℝ)^d * ((m : ℝ) * (2 * Real.exp (-(ε^2 * d)/2))) := by ring
        _ < (2:ℝ)^d * 1 := mul_lt_mul_of_pos_left hm hpow
        _ = (2:ℝ)^d := mul_one _
    rw [hcard]
    exact lt_of_le_of_lt hbound hlt
  have hex : ∃ z : Fin d → Bool, bad z < 1 := by
    by_contra hall
    push_neg at hall
    have hge : ∑ _z : Fin d → Bool, (1:ℝ) ≤ ∑ z : Fin d → Bool, bad z := by
      refine Finset.sum_le_sum ?_
      intro z _
      exact hall z
    exact not_lt_of_ge hge hsum_lt
  rcases hex with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  intro u
  by_contra hbad
  have hge : ε * d ≤ |∑ j : Fin d, w u j * bitSign (z j)| := le_of_lt (lt_of_not_ge hbad)
  have hone : (1:ℝ) ≤ bad z := by
    have hterm :
        (if ε * d ≤ |∑ j : Fin d, w u j * bitSign (z j)| then (1:ℝ) else 0) ≤ bad z := by
      dsimp only [bad]
      refine Finset.single_le_sum
        (f := fun u' => if ε * d ≤ |∑ j : Fin d, w u' j * bitSign (z j)| then (1:ℝ) else 0)
        ?_ (Finset.mem_univ u)
      intro u' _
      dsimp only
      split_ifs <;> norm_num
    simpa [hge] using hterm
  exact not_lt_of_ge hone hz

/-- Induction on `m` gives `m` sign vectors with small inner products. -/
theorem separated_code (m d : ℕ) (ε : ℝ)
    (htail : ∑ w : Fin d → Bool, (if ε * d ≤ |∑ j : Fin d, (if w j then (1:ℝ) else -1)| then (1:ℝ) else 0) ≤ (2:ℝ)^d * (2 * Real.exp (-(ε^2 * d)/2)))
    (hm : (m:ℝ) * (2 * Real.exp (-(ε^2 * d)/2)) < 1) :
    ∃ w : Fin m → Fin d → ℝ, (∀ u j, w u j = 1 ∨ w u j = -1) ∧
      ∀ u v, u ≠ v → |∑ j, w u j * w v j| ≤ ε * d := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun u => u.elim0, fun u => u.elim0⟩
  | succ m ih =>
    have hexp : 0 < 2 * Real.exp (-(ε^2 * d)/2) := by positivity
    have hm' : (m : ℝ) * (2 * Real.exp (-(ε^2 * d)/2)) < 1 := by
      push_cast at hm
      linarith
    rcases ih hm' with ⟨w, hw_sign, hw_sep⟩
    rcases exists_good_next hw_sign htail hm' with ⟨z, hz⟩
    refine ⟨Fin.lastCases (fun j => bitSign (z j)) w, ?_, ?_⟩
    · intro u j
      refine Fin.lastCases ?_ ?_ u
      · simpa using bitSign_eq_one_or_neg_one (z j)
      · intro u'
        simpa using hw_sign u' j
    · intro u v
      refine Fin.lastCases ?_ ?_ u
      · refine Fin.lastCases ?_ ?_ v
        · intro h
          exact (h rfl).elim
        · intro v' _
          have hcomm :
              ∑ j : Fin d, bitSign (z j) * w v' j = ∑ j : Fin d, w v' j * bitSign (z j) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            exact mul_comm _ _
          simpa [hcomm] using hz v'
      · intro u'
        refine Fin.lastCases ?_ ?_ v
        · intro _
          simpa using hz u'
        · intro v' huv
          have huv' : u' ≠ v' := fun h => huv (congrArg Fin.castSucc h)
          simpa using hw_sep u' v' huv'

end SparseEmbedding

#print axioms SparseEmbedding.separated_code
