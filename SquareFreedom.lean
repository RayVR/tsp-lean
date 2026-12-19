import SquareMoves
import SquareInterior

/-!
# A full change on one square or on one pair

If a square has zero or one partner, a change of one half is possible.
Each sign of the change satisfies all cut inequalities.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {x : V → V → ℝ}

private theorem price_gap {p : ℝ} (hp : 2 ≤ p) (hi : ∃ n : ℕ, p = ↑n) :
    p = 2 ∨ 3 ≤ p := by
  obtain ⟨n,rfl⟩ := hi
  have hn : 2 ≤ n := by exact_mod_cast hp
  rcases hn.eq_or_lt with h | h
  · exact .inl (by rw [← h]; norm_num)
  · exact .inr (by exact_mod_cast (show 3 ≤ n by omega))

private theorem unit_bound (d : Bool) (c : Bool × Bool → Bool) :
    |sign d * shift c| ≤ 1 := by
  cases d <;> simpa [sign] using shift_bound c

private theorem shifted {c : Bool × Bool → Bool} {d : Bool} (h : Along c d) :
    shift c ≠ 0 := by
  cases d <;> simp [h.shift_eq,sign]

theorem Frame.freedom_at (h : Frame v x) (i : I)
    (hi : ¬ ∃ j k, j ≠ k ∧ Partner v x i j ∧ Partner v x i k)
    (hint : ∀ f, ∃ n : ℕ, price x f = (n : ℝ))
    (hit : ∀ {f : V → Bool} {l : I}, l = i ∨ Partner v x i l →
      price x f = 2 → shift (view v f l) ≠ 0 →
      ∃ k, Partner v x l k ∧ shift (view v f k) ≠ 0) :
    ∃ t : I → ℝ, (∀ i, t i = 0 ∨ t i = 1 ∨ t i = -1) ∧ (∃ i, t i ≠ 0) ∧
      ∀ f, PathSubtour.Nonconstant f →
        |∑ i, t i * shift (view v f i)| ≤ price x f - 2 := by
  classical
  by_cases hm : ∃ j, Partner v x i j
  · obtain ⟨j,hp⟩ := hm
    have hij := hp.ne
    have huniq {k : I} (hk : Partner v x i k) : k = j := by
      by_contra hn
      exact hi ⟨k,j,hn,hk,hp⟩
    have hrev {k : I} (hk : Partner v x j k) : k = i := by
      by_contra hn
      exact hk.ne (huniq (h.partner_trans (Ne.symm hn) hp hk)).symm
    obtain ⟨d,e,hp⟩ := hp
    let t := fun l => if l = i then sign d else if l = j then -sign e else 0
    refine ⟨t,?_,⟨i,by cases d <;> simp [t,sign]⟩,?_⟩
    · intro l
      unfold t
      split_ifs <;> cases d <;> cases e <;> simp [sign]
    intro f hf
    have hsum : (∑ l, t l * shift (view v f l)) =
        sign d * shift (view v f i) - sign e * shift (view v f j) := by
      rw [← sum_subset (subset_univ ({i,j} : Finset I)) ?_,sum_pair hij]
      · simp [t,hij.symm,sub_eq_add_neg]
      intro l _ hl
      simp only [mem_insert,mem_singleton,not_or] at hl
      simp [t,hl]
    rw [hsum]
    have ha := unit_bound d (view v f i)
    have hb := unit_bound e (view v f j)
    by_cases h4 : 4 ≤ price x f
    · exact (abs_sub _ _).trans (by linarith)
    have hsmall := lt_of_not_ge h4
    have hz := h.opposed hp hsmall
    rcases price_gap (h.price_ge hf) (hint f) with he | he
    · have heq : sign d * shift (view v f i) = sign e * shift (view v f j) := by
        by_cases hne : shift (view v f i) = 0
        · by_cases hnj : shift (view v f j) = 0
          · simp [hne,hnj]
          obtain ⟨k,hk,hsk⟩ := hit (.inr ⟨d,e,hp⟩) he hnj
          rw [hrev hk] at hsk
          exact (hsk hne).elim
        obtain ⟨k,hk,hsk⟩ := hit (.inl rfl) he hne
        rw [huniq hk] at hsk
        exact hz hne hsk
      simp [heq,he]
    by_cases hne : shift (view v f i) = 0
    · simpa [hne] using hb.trans (show (1 : ℝ) ≤ price x f - 2 by linarith)
    by_cases hnj : shift (view v f j) = 0
    · simpa [hnj] using ha.trans (show (1 : ℝ) ≤ price x f - 2 by linarith)
    rw [hz hne hnj,sub_self,abs_zero]
    linarith
  refine ⟨fun l => if l = i then 1 else 0,fun l => by by_cases hl : l = i <;> simp [hl],⟨i,by simp⟩,?_⟩
  intro f hf
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte]
  rcases price_gap (h.price_ge hf) (hint f) with he | he
  · have hz : shift (view v f i) = 0 := by
      apply Classical.byContradiction
      intro hh
      obtain ⟨k,hk,_⟩ := hit (.inl rfl) he hh
      exact hm ⟨k,hk⟩
    simp [hz,he]
  exact (shift_bound _).trans (by linarith)

#print axioms Frame.freedom_at

theorem Point.freedom (h : Point v x)
    (ht : ¬ TwoPartners v x) :
    ∃ t : I → ℝ, (∀ i, t i = 0 ∨ t i = 1 ∨ t i = -1) ∧ (∃ i, t i ≠ 0) ∧
      ∀ f, PathSubtour.Nonconstant f →
        |∑ i, t i * shift (view v f i)| ≤ price x f - 2 := by
  classical
  obtain ⟨i,hi⟩ := not_forall.mp ht
  apply h.freedom_at i hi (h.integer_price i)
  intro f l _ hf hs
  obtain ⟨d,hd⟩ := (shift_cases _).resolve_left hs
  obtain ⟨k,e,hk,he⟩ := h.partner_of_along hf hd
  exact ⟨k,⟨d,e,hk,f,hf,hd,he⟩, shifted he⟩

#print axioms Point.freedom

end
end SquareAxes
