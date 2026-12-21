import PriceSplice

/-!
# Six labels for the square of a cycle

Each four consecutive labels are distinct in the linear order.
The two ends specify the omitted state at vertex zero.
-/

namespace RailBridge.Paired.CycleBand

def first (k : Fin 4) : Fin 3 → Fin 6 :=
  if k < 2 then ![0,2,3] else ![0,4,2]

def last : Fin 4 → Fin 3 → Fin 6 :=
  ![![4,5,1], ![2,5,0], ![3,5,1], ![3,4,1]]

abbrev Distinct (a b c d : Fin 6) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

abbrev Labels (m : ℕ) (k : Fin 4) (l : ℕ → Fin 6) : Prop :=
  (∀ i : Fin (m-2), Distinct (l i) (l (i.val+1)) (l (i.val+2)) (l (i.val+3))) ∧
  (∀ h : Fin 6, ∃ i : Fin (m+1), l i = h) ∧
  l 0 = first k 0 ∧ l 1 = first k 1 ∧ l 2 = first k 2 ∧
  l (m-2) = last k 0 ∧ l (m-1) = last k 1 ∧ l m = last k 2

private def seed : Fin 4 → Fin 4 → List (Fin 6) :=
  ![![[0,2,3,1,0,4,5,1], [0,2,3,1,4,2,5,0], [0,4,2,1,0,3,5,1], [0,4,2,1,5,3,4,1]],
    ![[0,2,3,1,0,2,4,5,1], [0,2,3,1,0,4,2,5,0], [0,4,2,1,0,4,3,5,1], [0,4,2,1,0,5,3,4,1]],
    ![[0,2,3,1,0,2,3,4,5,1], [0,2,3,1,0,4,3,2,5,0], [0,4,2,1,0,4,2,3,5,1], [0,4,2,1,0,5,2,3,4,1]],
    ![[0,2,3,1,0,5,2,3,4,5,1], [0,2,3,1,0,4,3,1,2,5,0],
      [0,4,2,1,0,5,2,4,3,5,1], [0,4,2,1,0,4,2,5,3,4,1]]]

private theorem initial (m : ℕ) (hm : 7 ≤ m) (hn : m ≤ 10) (k : Fin 4) :
    ∃ l, Labels m k l := by
  refine ⟨fun i => ((seed ((m-7 : ℕ) : Fin 4) k)[i]?).getD 0, ?_⟩
  interval_cases m <;> fin_cases k <;> decide

private theorem repeat_four {m : ℕ} {k : Fin 4} {l : ℕ → Fin 6}
    (hm : 7 ≤ m) (h : Labels m k l) : ∃ a, Labels (m+4) k a := by
  let a := fun i : ℕ => if i < 4 then l i else l (i-4)
  have ha (j : ℕ) : a (j+4) = l j := by simp [a]
  obtain ⟨hd,hu,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  refine ⟨a,?_,?_,h₀,h₁,h₂,?_,?_,?_⟩
  · rintro ⟨i,hi⟩
    change Distinct (a i) (a (i+1)) (a (i+2)) (a (i+3))
    by_cases h4 : i < 4
    · have h := hd ⟨0,by omega⟩
      change Distinct (l 0) (l 1) (l 2) (l 3) at h
      interval_cases i <;> norm_num [a, Distinct] at h ⊢ <;> omega
    · simp only [a, if_neg (by omega : ¬ i < 4), if_neg (by omega : ¬ i+1 < 4),
        if_neg (by omega : ¬ i+2 < 4), if_neg (by omega : ¬ i+3 < 4)]
      rw [show i+1-4 = i-4+1 by omega, show i+2-4 = i-4+2 by omega,
        show i+3-4 = i-4+3 by omega]
      exact hd ⟨i-4, by omega⟩
  · intro j
    obtain ⟨i,hi⟩ := hu j
    exact ⟨⟨i.val+4, by omega⟩, (ha _).trans hi⟩
  · rw [show m+4-2 = m-2+4 by omega, ha, h₃]
  · rw [show m+4-1 = m-1+4 by omega, ha, h₄]
  · exact (ha m).trans h₅

theorem exists_labels (m : ℕ) (hm : 7 ≤ m) (k : Fin 4) : ∃ l, Labels m k l := by
  by_cases h : m ≤ 10
  · exact initial m hm h k
  · obtain ⟨l,hl⟩ := exists_labels (m-4) (by omega) k
    simpa only [Nat.sub_add_cancel (show 4 ≤ m by omega)] using
      repeat_four (show 7 ≤ m-4 by omega) hl
termination_by m

#print axioms exists_labels

end RailBridge.Paired.CycleBand
