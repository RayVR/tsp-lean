import PackingSquares

/-!
Exact-cover rows give packing inequalities for positive semidefinite moments.
-/

namespace CoverSquares

open Finset

noncomputable section

variable {E J : Type*} [DecidableEq E]

/-- Two elements conflict when one exact-cover row contains the two elements. -/
def ShareRow (R : J → Finset E) (e f : E) : Prop :=
  ∃ j, e ∈ R j ∧ f ∈ R j

/-- Two different elements in one exact-cover row have zero joint moment. -/
theorem pair_moment_zero {t : ℕ} {m : Finset E → ℝ}
    (h : Localizing.PSD t m) (ht : 2 ≤ t) (R : J → Finset E)
    (hrow : ∀ j e, ∑ f ∈ R j, m {e,f} = m {e})
    {j : J} {e f : E} (he : e ∈ R j) (hf : f ∈ R j) (hef : e ≠ f) :
    m {e,f} = 0 := by
  have hnonneg (g : E) : 0 ≤ m {e,g} := by
    apply Localizing.psd_nonneg h
    exact (card_insert_le e {g}).trans (by simp; omega)
  have hsubset : ({e,f} : Finset E) ⊆ R j := by
    intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact he
    · exact hf
  have hsum := sum_le_sum_of_subset_of_nonneg hsubset
    (fun g _ _ => hnonneg g)
  rw [hrow j e] at hsum
  have hle : m {e} + m {e,f} ≤ m {e} := by
    simpa [hef] using hsum
  linarith [hnonneg f]

/-- A row conflict in each large subset gives the integral count bound. -/
theorem independent_count_le {k t : ℕ} {F : Finset E} {m : Finset E → ℝ}
    (h : Localizing.PSD t m) (hk : 1 ≤ k) (ht : 2 ≤ t) (hd : k+1 ≤ 2*t)
    (R : J → Finset E) (hrow : ∀ j e, ∑ f ∈ R j, m {e,f} = m {e})
    (hc : ∀ B ∈ F.powersetCard (k+1),
      ∃ e ∈ B, ∃ f ∈ B, e ≠ f ∧ ShareRow R e f) :
    (∑ e ∈ F, m {e}) ≤ (k : ℝ) * m ∅ := by
  apply MatchingFactorial.independent_count_le h hk ht hd
  intro B hB
  obtain ⟨e,he,f,hf,hef,j,hej,hfj⟩ := hc B hB
  exact ⟨e,he,f,hf,hef,pair_moment_zero h ht R hrow hej hfj hef⟩

/-- The rows in `W` that one element covers. -/
def coveredRows [DecidableEq J] (R : J → Finset E) (W : Finset J) (e : E) : Finset J :=
  W.filter fun j => e ∈ R j

/-- A cardinality deficit forces two selected elements to share one row. -/
theorem exists_shareRow_of_cover [DecidableEq J] {k q : ℕ} {F : Finset E}
    (R : J → Finset E) (W : Finset J)
    (hcover : ∀ e ∈ F, q ≤ (coveredRows R W e).card)
    (hsmall : W.card < q * (k+1))
    {B : Finset E} (hB : B ∈ F.powersetCard (k+1)) :
    ∃ e ∈ B, ∃ f ∈ B, e ≠ f ∧ ShareRow R e f := by
  obtain ⟨hBF,hBcard⟩ := mem_powersetCard.mp hB
  by_contra hn
  have hsame {e f : E} (he : e ∈ B) (hf : f ∈ B) (hs : ShareRow R e f) : e = f := by
    by_contra hef
    exact hn ⟨e,he,f,hf,hef,hs⟩
  let C : ↑B → Finset J := fun e => coveredRows R W e.1
  let row : (Σ e : ↑B, ↑(C e)) → ↑W := fun z =>
    ⟨z.2.1,(mem_filter.mp z.2.2).1⟩
  have hinj : Function.Injective row := by
    rintro ⟨⟨e,he⟩,⟨j,hj⟩⟩ ⟨⟨f,hf⟩,⟨l,hl⟩⟩ hval
    have hjl : j = l := congrArg Subtype.val hval
    have hs : ShareRow R e f := by
      refine ⟨j,(mem_filter.mp hj).2,?_⟩
      rw [hjl]
      exact (mem_filter.mp hl).2
    have hef : e = f := hsame he hf hs
    subst f
    subst l
    rfl
  have hcardle := Fintype.card_le_of_injective row hinj
  have hsumlower : ∑ e : ↑B, q ≤ ∑ e : ↑B, (C e).card := by
    apply sum_le_sum
    intro e _
    exact hcover e (hBF e.2)
  simp only [Fintype.card_sigma,Fintype.card_coe] at hcardle
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe] at hsumlower
  have hlow : q * (k+1) ≤ ∑ e : ↑B, (C e).card := by
    simpa [hBcard,Nat.mul_comm] using hsumlower
  omega

/-- A row-packing count gives a checkable exact-cover inequality. -/
theorem packing_count_le [DecidableEq J] {k q t : ℕ} {F : Finset E}
    {m : Finset E → ℝ} (h : Localizing.PSD t m)
    (hk : 1 ≤ k) (ht : 2 ≤ t) (hd : k+1 ≤ 2*t)
    (R : J → Finset E) (hrow : ∀ j e, ∑ f ∈ R j, m {e,f} = m {e})
    (W : Finset J) (hcover : ∀ e ∈ F, q ≤ (coveredRows R W e).card)
    (hsmall : W.card < q * (k+1)) :
    (∑ e ∈ F, m {e}) ≤ (k : ℝ) * m ∅ := by
  apply independent_count_le h hk ht hd R hrow
  intro B hB
  exact exists_shareRow_of_cover R W hcover hsmall hB

/-- Each matching row contains the edges incident to one vertex. -/
def incidentRow [Fintype E] [DecidableEq J]
    (left right : E → J) (j : J) : Finset E :=
  univ.filter fun e => left e = j ∨ right e = j

/-- The square system proves the odd-set inequality for internal matching edges. -/
theorem odd_set_count_le [Fintype E] [DecidableEq J] {k t : ℕ}
    {m : Finset E → ℝ} (h : Localizing.PSD t m)
    (hk : 1 ≤ k) (ht : 2 ≤ t) (hd : k+1 ≤ 2*t)
    (left right : E → J)
    (hrow : ∀ j e, ∑ f ∈ incidentRow left right j, m {e,f} = m {e})
    (W : Finset J) (hWcard : W.card = 2*k+1) (F : Finset E)
    (hinside : ∀ e ∈ F,
      left e ∈ W ∧ right e ∈ W ∧ left e ≠ right e) :
    (∑ e ∈ F, m {e}) ≤ (k : ℝ) * m ∅ := by
  apply packing_count_le h hk ht hd (incidentRow left right) hrow W
      (q := 2)
  · intro e he
    obtain ⟨hlef,hright,hne⟩ := hinside e he
    have hsubset : ({left e,right e} : Finset J) ⊆
        coveredRows (incidentRow left right) W e := by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact mem_filter.mpr ⟨hlef,by simp [incidentRow]⟩
      · exact mem_filter.mpr ⟨hright,by simp [incidentRow]⟩
    have hpair : ({left e,right e} : Finset J).card = 2 := by
      simp [hne]
    rw [← hpair]
    exact card_le_card hsubset
  · rw [hWcard]
    omega

#print axioms pair_moment_zero
#print axioms independent_count_le
#print axioms exists_shareRow_of_cover
#print axioms packing_count_le
#print axioms odd_set_count_le

end

end CoverSquares
