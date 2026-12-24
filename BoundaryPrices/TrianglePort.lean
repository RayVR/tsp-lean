import StarPrices

/-!
# Sharp transfer overhead between a triangle and an edge gadget

The test uses nine color assignments. The less frequent color occurs once in each triple.
The functions `f` and `g` give the triangle vertex label of each stub of the two triples.
Each label occurs two times in total.

* If all three labels split (`f` is injective), the minimum overhead is `w + 6 * a`.
* If only one label splits, the minimum overhead is `w + 2 * a`.

The lower bound adds the comparisons of one transversal of the nine words.
The identity holds for all real `w`.
-/

namespace RailBridge.Paired

/-- The triple with the entries `x`, `y` and `z`. -/
private def tri (x y z : Fin 3) : Fin 3 → Fin 3 := ![x, y, z]

/-- Each function on `Fin 3` is the triple of its three values. -/
private theorem eq_tri (f : Fin 3 → Fin 3) : f = tri (f 0) (f 1) (f 2) := by
  funext i
  fin_cases i <;> rfl

/-- The two layouts of a labelling in which each label occurs two times.

The left case has three split labels and a transversal of three words with equal labels.
The right case has one word with equal labels and a transversal through that word. -/
private theorem layout_tri : ∀ a₀ a₁ a₂ b₀ b₁ b₂ : Fin 3,
    (∀ l : Fin 3, (Finset.filter (fun i : Fin 3 => tri a₀ a₁ a₂ i = l) Finset.univ).card +
        (Finset.filter (fun j : Fin 3 => tri b₀ b₁ b₂ j = l) Finset.univ).card = 2) →
      (Function.Injective (tri a₀ a₁ a₂) ∧ ∃ s₀ s₁ s₂ : Fin 3,
          Function.Bijective (tri s₀ s₁ s₂) ∧
            ∀ i : Fin 3, tri a₀ a₁ a₂ i = tri b₀ b₁ b₂ (tri s₀ s₁ s₂ i)) ∨
      (¬Function.Injective (tri a₀ a₁ a₂) ∧
        (∃ s₀ s₁ s₂ : Fin 3, Function.Bijective (tri s₀ s₁ s₂) ∧
          (tri a₀ a₁ a₂ 0 = tri b₀ b₁ b₂ (tri s₀ s₁ s₂ 0) ∨
            tri a₀ a₁ a₂ 1 = tri b₀ b₁ b₂ (tri s₀ s₁ s₂ 1) ∨
            tri a₀ a₁ a₂ 2 = tri b₀ b₁ b₂ (tri s₀ s₁ s₂ 2))) ∧
        ∃ i₀ j₀ : Fin 3, ∀ i j : Fin 3,
          tri a₀ a₁ a₂ i = tri b₀ b₁ b₂ j → i = i₀ ∧ j = j₀) := by
  decide +kernel

/-- A price with mono value `c` and split values `v` is admissible if the split values have
a sum that is not positive and `c + 2 * v i ≤ 0` for each split state. -/
private theorem exists_price {c : ℝ} {v : Fin 3 → ℝ} (hv : v 0 + v 1 + v 2 ≤ 0)
    (hc : ∀ i, c + 2 * v i ≤ 0) :
    ∃ z : Fin 4 → ℝ, PriceBound z ∧ ∀ i : Fin 3, z i.succ = v i := by
  obtain ⟨z, h0, hs⟩ : ∃ z : Fin 4 → ℝ, z 0 = c ∧ ∀ i : Fin 3, z i.succ = v i :=
    ⟨Fin.cons c v, by simp, fun i => by simp⟩
  refine ⟨z, ?_, hs⟩
  unfold PriceBound
  refine ⟨?_, fun i _ hi _ _ => Or.inl ?_⟩
  · have e : z (0 : Fin 3).succ + z (1 : Fin 3).succ + z (2 : Fin 3).succ ≤ 0 := by
      rw [hs, hs, hs]
      exact hv
    exact e
  · revert hi
    refine Fin.cases (fun h => (h rfl).elim) (fun k _ => ?_) i
    rw [h0, hs]
    exact hc k

/-- The split values `2 * a` at state `k` and `-a` at the other two states have sum zero. -/
private theorem spike_sum (a : ℝ) (k : Fin 3) :
    (if (0 : Fin 3) = k then 2 * a else -a) + (if (1 : Fin 3) = k then 2 * a else -a) +
      (if (2 : Fin 3) = k then 2 * a else -a) = 0 := by
  have hk : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hk k with rfl | rfl | rfl
  · rw [if_pos (rfl : (0 : Fin 3) = 0), if_neg (by decide : ¬(1 : Fin 3) = 0),
      if_neg (by decide : ¬(2 : Fin 3) = 0)]
    ring
  · rw [if_neg (by decide : ¬(0 : Fin 3) = 1), if_pos (rfl : (1 : Fin 3) = 1),
      if_neg (by decide : ¬(2 : Fin 3) = 1)]
    ring
  · rw [if_neg (by decide : ¬(0 : Fin 3) = 2), if_neg (by decide : ¬(1 : Fin 3) = 2),
      if_pos (rfl : (2 : Fin 3) = 2)]
    ring

/-- An admissible price with split value `2 * a` at state `k` and `-a` at the other two. -/
private theorem exists_spike {a : ℝ} (ha : 0 ≤ a) (k : Fin 3) :
    ∃ z : Fin 4 → ℝ, PriceBound z ∧ ∀ i : Fin 3, z i.succ = if i = k then 2 * a else -a := by
  refine exists_price (c := -(4 * a)) (v := fun i => if i = k then 2 * a else -a)
    (spike_sum a k).le (fun i => ?_)
  show -(4 * a) + 2 * (if i = k then 2 * a else -a) ≤ 0
  split_ifs <;> linarith

/-- The sum of the comparisons on the transversal `s` bounds the overhead `c`. -/
private theorem transversal_bound {f g : Fin 3 → Fin 3} {a w c : ℝ} {α β : Fin 4 → ℝ}
    (hα : PriceBound α) (hβ : PriceBound β)
    (h : ∀ i j : Fin 3, α i.succ + β j.succ - w + c ≥ if f i = g j then 6 * a else 0)
    {s : Fin 3 → Fin 3} (hs : Function.Bijective s) :
    (if f 0 = g (s 0) then 6 * a else 0) + (if f 1 = g (s 1) then 6 * a else 0) +
      (if f 2 = g (s 2) then 6 * a else 0) ≤ 3 * (c - w) := by
  have hα' : α (0 : Fin 3).succ + α (1 : Fin 3).succ + α (2 : Fin 3).succ ≤ 0 := hα.1
  have hβ' : β (0 : Fin 3).succ + β (1 : Fin 3).succ + β (2 : Fin 3).succ ≤ 0 := hβ.1
  have hsum : (Finset.univ.sum fun i : Fin 3 => β (s i).succ) =
      Finset.univ.sum fun j : Fin 3 => β j.succ :=
    Fintype.sum_bijective s hs (fun i => β (s i).succ) (fun j => β j.succ) (fun _ => rfl)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
  have h0 := h 0 (s 0)
  have h1 := h 1 (s 1)
  have h2 := h 2 (s 2)
  linarith

/-- Sharp transfer overhead on the nine cross words.

`f i` and `g j` are the triangle vertex labels of stub `i` of the first triple and of stub `j`
of the second triple. `hfg` says that each label occurs two times in total. The triangle value
of the word `(i, j)` is `6 * a` if the labels are equal, and zero if they are not equal.

The minimum overhead `c`, for which two admissible prices make the edge row dominate the
triangle on all nine words, is `w + 6 * a` if all three labels split (`f` is injective), and
`w + 2 * a` if only one label splits. -/
theorem transfer_overhead_isLeast (f g : Fin 3 → Fin 3)
    (hfg : ∀ l : Fin 3, (Finset.filter (fun i : Fin 3 => f i = l) Finset.univ).card +
      (Finset.filter (fun j : Fin 3 => g j = l) Finset.univ).card = 2)
    {a : ℝ} (ha : 0 ≤ a) (w : ℝ) :
    IsLeast {c : ℝ | ∃ α β : Fin 4 → ℝ, PriceBound α ∧ PriceBound β ∧
        ∀ i j : Fin 3, α i.succ + β j.succ - w + c ≥ if f i = g j then 6 * a else 0}
      (w + if Function.Injective f then 6 * a else 2 * a) := by
  have key := layout_tri (f 0) (f 1) (f 2) (g 0) (g 1) (g 2)
  rw [← eq_tri f, ← eq_tri g] at key
  rcases key hfg with ⟨hinj, s₀, s₁, s₂, hs, hm⟩ | ⟨hinj, ⟨s₀, s₁, s₂, hs, hm⟩, i₀, j₀, huniq⟩
  · rw [if_pos hinj]
    refine ⟨?_, fun c hc => ?_⟩
    · obtain ⟨z, hz, hzs⟩ : ∃ z : Fin 4 → ℝ, PriceBound z ∧ ∀ i : Fin 3, z i.succ = 0 :=
        exists_price (c := 0) (v := fun _ => 0) (by simp) (fun _ => by simp)
      refine ⟨z, z, hz, hz, fun i j => ?_⟩
      rw [hzs, hzs]
      split_ifs <;> linarith
    · obtain ⟨α, β, hα, hβ, hc⟩ := hc
      have hb := transversal_bound hα hβ hc hs
      rw [if_pos (hm 0), if_pos (hm 1), if_pos (hm 2)] at hb
      linarith
  · rw [if_neg hinj]
    refine ⟨?_, fun c hc => ?_⟩
    · obtain ⟨α, hα, hαs⟩ := exists_spike ha i₀
      obtain ⟨β, hβ, hβs⟩ := exists_spike ha j₀
      refine ⟨α, β, hα, hβ, fun i j => ?_⟩
      rw [hαs, hβs]
      have h1 : -a ≤ if i = i₀ then 2 * a else -a := by split_ifs <;> linarith
      have h2 : -a ≤ if j = j₀ then 2 * a else -a := by split_ifs <;> linarith
      by_cases h : f i = g j
      · obtain ⟨hi, hj⟩ := huniq i j h
        rw [if_pos h, if_pos hi, if_pos hj]
        linarith
      · rw [if_neg h]
        linarith
    · obtain ⟨α, β, hα, hβ, hc⟩ := hc
      have hb := transversal_bound hα hβ hc hs
      have n0 : (0 : ℝ) ≤ if f 0 = g (tri s₀ s₁ s₂ 0) then 6 * a else 0 := by
        split_ifs <;> linarith
      have n1 : (0 : ℝ) ≤ if f 1 = g (tri s₀ s₁ s₂ 1) then 6 * a else 0 := by
        split_ifs <;> linarith
      have n2 : (0 : ℝ) ≤ if f 2 = g (tri s₀ s₁ s₂ 2) then 6 * a else 0 := by
        split_ifs <;> linarith
      rcases hm with h | h | h <;> rw [if_pos h] at hb <;> linarith

#print axioms transfer_overhead_isLeast

end RailBridge.Paired
