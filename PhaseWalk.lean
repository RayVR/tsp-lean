import CutObjectives
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.IntervalCases

/-!
# A short walk through at most three locations of each parity

Select one city in each class of distance zero.
The pairs at distance three are a matching.
With three cities of each parity, the walk uses no such pair.
-/

namespace FractionalCuts

open Finset TSPRealTours

variable {V : Type} [Fintype V] [DecidableEq V]

def phaseSeparated (d : V → V → ℕ) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 0 < d a b

lemma exists_phase_representatives (d : V → V → ℕ) (p : V → Bool) (q : Bool)
    (hsym : ∀ a b, d a b = d b a) (hdiag : ∀ a, d a a = 0) :
    ∃ R : Finset V,
      phaseSeparated d R ∧
      (∀ r ∈ R, p r = q) ∧
      ∀ x, p x = q → ∃ r ∈ R, d x r = 0 := by
  classical
  let C : Finset (Finset V) :=
    Finset.univ.filter fun A => phaseSeparated d A ∧ ∀ a ∈ A, p a = q
  have hC : C.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [C, phaseSeparated]
  obtain ⟨R, hRC, hmax⟩ := Finset.exists_max_image C Finset.card hC
  refine ⟨R, (Finset.mem_filter.mp hRC).2.1, (Finset.mem_filter.mp hRC).2.2, ?_⟩
  intro x hx
  by_contra hzero
  have hpos : ∀ r ∈ R, 0 < d x r := by
    intro r hr
    exact Nat.pos_of_ne_zero fun h => hzero ⟨r, hr, h⟩
  have hins : insert x R ∈ C := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact hpos b hb
      · rw [hsym]
        exact Nat.pos_of_ne_zero fun h => hzero ⟨a, ha, h⟩
      · exact (Finset.mem_filter.mp hRC).2.1 a ha b hb hab
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hx
      · exact (Finset.mem_filter.mp hRC).2.2 a ha
  have hxn : x ∉ R := by
    intro hxR
    exact hzero ⟨x, hxR, hdiag x⟩
  have := hmax (insert x R) hins
  rw [Finset.card_insert_of_not_mem hxn] at this
  omega

omit [Fintype V] [DecidableEq V] in
private lemma same_phase_cost_two {d : V → V → ℕ} {p : V → Bool}
    (hpar : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    (hdiam : ∀ a b, d a b ≤ 3) {a b : V}
    (hp : p a = p b) (hpos : 0 < d a b) : d a b = 2 := by
  have hm := hpar a b
  rw [if_pos hp] at hm
  have hd := hdiam a b
  omega

omit [Fintype V] [DecidableEq V] in
private lemma opposite_phase_cost {d : V → V → ℕ} {p : V → Bool}
    (hpar : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    (hdiam : ∀ a b, d a b ≤ 3) {a b : V}
    (hp : p a ≠ p b) : d a b = 1 ∨ d a b = 3 := by
  have hm := hpar a b
  rw [if_neg hp] at hm
  have hd := hdiam a b
  omega

omit [Fintype V] [DecidableEq V] in
private lemma opposite_phase_cost_one {d : V → V → ℕ} {p : V → Bool}
    (hpar : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    (hdiam : ∀ a b, d a b ≤ 3) {a b : V}
    (hp : p a ≠ p b) (h3 : d a b ≠ 3) : d a b = 1 := by
  rcases opposite_phase_cost hpar hdiam hp with h | h
  · exact h
  · exact (h3 h).elim

private lemma avoid_matching_22 {A B : Type} (R : A → B → Prop)
    (a₁ a₂ : A) (b₁ b₂ : B) (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (hrow : ∀ a b c, R a b → R a c → b = c)
    (hcol : ∀ a b c, R a b → R c b → a = c) :
    (¬R a₂ b₁ ∧ ¬R a₁ b₂) ∨ (¬R a₂ b₂ ∧ ¬R a₁ b₁) := by
  have hr1 : ¬(R a₁ b₁ ∧ R a₁ b₂) := fun h => hb (hrow a₁ b₁ b₂ h.1 h.2)
  have hr2 : ¬(R a₂ b₁ ∧ R a₂ b₂) := fun h => hb (hrow a₂ b₁ b₂ h.1 h.2)
  have hc1 : ¬(R a₁ b₁ ∧ R a₂ b₁) := fun h => ha (hcol a₁ b₁ a₂ h.1 h.2)
  have hc2 : ¬(R a₁ b₂ ∧ R a₂ b₂) := fun h => ha (hcol a₁ b₂ a₂ h.1 h.2)
  tauto

private lemma avoid_matching_31 {A B : Type} (R : A → B → Prop)
    (a₁ a₂ a₃ : A) (b : B) (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hcol : ∀ a b c, R a b → R c b → a = c) :
    (¬R a₁ b ∧ ¬R a₂ b) ∨ (¬R a₁ b ∧ ¬R a₃ b) ∨
      (¬R a₂ b ∧ ¬R a₃ b) := by
  have hc12 : ¬(R a₁ b ∧ R a₂ b) := fun h => h12 (hcol a₁ b a₂ h.1 h.2)
  have hc13 : ¬(R a₁ b ∧ R a₃ b) := fun h => h13 (hcol a₁ b a₃ h.1 h.2)
  have hc23 : ¬(R a₂ b ∧ R a₃ b) := fun h => h23 (hcol a₂ b a₃ h.1 h.2)
  tauto

private lemma avoid_matching_32 {A B : Type} (R : A → B → Prop)
    (a₁ a₂ a₃ : A) (b₁ b₂ : B)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) (hb : b₁ ≠ b₂)
    (hrow : ∀ a b c, R a b → R a c → b = c)
    (hcol : ∀ a b c, R a b → R c b → a = c) :
    (¬R a₁ b₁ ∧ ¬R a₂ b₁ ∧ ¬R a₂ b₂ ∧ ¬R a₃ b₂) ∨
    (¬R a₁ b₂ ∧ ¬R a₂ b₂ ∧ ¬R a₂ b₁ ∧ ¬R a₃ b₁) ∨
    (¬R a₁ b₁ ∧ ¬R a₃ b₁ ∧ ¬R a₃ b₂ ∧ ¬R a₂ b₂) ∨
    (¬R a₁ b₂ ∧ ¬R a₃ b₂ ∧ ¬R a₃ b₁ ∧ ¬R a₂ b₁) ∨
    (¬R a₂ b₁ ∧ ¬R a₁ b₁ ∧ ¬R a₁ b₂ ∧ ¬R a₃ b₂) ∨
    (¬R a₂ b₂ ∧ ¬R a₁ b₂ ∧ ¬R a₁ b₁ ∧ ¬R a₃ b₁) := by
  have hr1 : R a₁ b₁ → ¬R a₁ b₂ := fun h h' => hb (hrow a₁ b₁ b₂ h h')
  have hr2 : R a₂ b₁ → ¬R a₂ b₂ := fun h h' => hb (hrow a₂ b₁ b₂ h h')
  have hr3 : R a₃ b₁ → ¬R a₃ b₂ := fun h h' => hb (hrow a₃ b₁ b₂ h h')
  have hc12_1 : R a₁ b₁ → ¬R a₂ b₁ := fun h h' => h12 (hcol a₁ b₁ a₂ h h')
  have hc13_1 : R a₁ b₁ → ¬R a₃ b₁ := fun h h' => h13 (hcol a₁ b₁ a₃ h h')
  have hc23_1 : R a₂ b₁ → ¬R a₃ b₁ := fun h h' => h23 (hcol a₂ b₁ a₃ h h')
  have hc12_2 : R a₁ b₂ → ¬R a₂ b₂ := fun h h' => h12 (hcol a₁ b₂ a₂ h h')
  have hc13_2 : R a₁ b₂ → ¬R a₃ b₂ := fun h h' => h13 (hcol a₁ b₂ a₃ h h')
  have hc23_2 : R a₂ b₂ → ¬R a₃ b₂ := fun h h' => h23 (hcol a₂ b₂ a₃ h h')
  by_cases h11 : R a₁ b₁
  · have h12' : ¬R a₁ b₂ := hr1 h11
    have h21 : ¬R a₂ b₁ := hc12_1 h11
    have h31 : ¬R a₃ b₁ := hc13_1 h11
    by_cases h22 : R a₂ b₂
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨h12', hc23_2 h22, h31, h21⟩)))
    · exact Or.inr (Or.inl ⟨h12', h22, h21, h31⟩)
  · by_cases h12' : R a₁ b₂
    · have h22 : ¬R a₂ b₂ := hc12_2 h12'
      have h32 : ¬R a₃ b₂ := hc13_2 h12'
      by_cases h21 : R a₂ b₁
      · exact Or.inr (Or.inr (Or.inl ⟨h11, hc23_1 h21, h32, h22⟩))
      · exact Or.inl ⟨h11, h21, h22, h32⟩
    · rcases avoid_matching_22 R a₂ a₃ b₁ b₂ h23 hb hrow hcol with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2, h12', h11, h.1⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h11, h12', h.1⟩))))

private lemma avoid_matching_33 {A B : Type} (R : A → B → Prop)
    (a₁ a₂ a₃ : A) (b₁ b₂ b₃ : B)
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃)
    (hrow : ∀ a b c, R a b → R a c → b = c)
    (hcol : ∀ a b c, R a b → R c b → a = c) :
    (¬R a₁ b₁ ∧ ¬R a₂ b₁ ∧ ¬R a₂ b₂ ∧ ¬R a₃ b₂ ∧ ¬R a₃ b₃ ∧ ¬R a₁ b₃) ∨
    (¬R a₁ b₁ ∧ ¬R a₂ b₁ ∧ ¬R a₂ b₃ ∧ ¬R a₃ b₃ ∧ ¬R a₃ b₂ ∧ ¬R a₁ b₂) ∨
    (¬R a₁ b₂ ∧ ¬R a₂ b₂ ∧ ¬R a₂ b₁ ∧ ¬R a₃ b₁ ∧ ¬R a₃ b₃ ∧ ¬R a₁ b₃) ∨
    (¬R a₁ b₂ ∧ ¬R a₂ b₂ ∧ ¬R a₂ b₃ ∧ ¬R a₃ b₃ ∧ ¬R a₃ b₁ ∧ ¬R a₁ b₁) ∨
    (¬R a₁ b₃ ∧ ¬R a₂ b₃ ∧ ¬R a₂ b₁ ∧ ¬R a₃ b₁ ∧ ¬R a₃ b₂ ∧ ¬R a₁ b₂) ∨
    (¬R a₁ b₃ ∧ ¬R a₂ b₃ ∧ ¬R a₂ b₂ ∧ ¬R a₃ b₂ ∧ ¬R a₃ b₁ ∧ ¬R a₁ b₁) := by
  have row (a : A) :
      (R a b₁ → ¬R a b₂) ∧ (R a b₁ → ¬R a b₃) ∧ (R a b₂ → ¬R a b₃) := by
    refine ⟨fun h h' => hb12 (hrow a b₁ b₂ h h'),
      fun h h' => hb13 (hrow a b₁ b₃ h h'), fun h h' => hb23 (hrow a b₂ b₃ h h')⟩
  have col (b : B) :
      (R a₁ b → ¬R a₂ b) ∧ (R a₁ b → ¬R a₃ b) ∧ (R a₂ b → ¬R a₃ b) := by
    refine ⟨fun h h' => ha12 (hcol a₁ b a₂ h h'),
      fun h h' => ha13 (hcol a₁ b a₃ h h'), fun h h' => ha23 (hcol a₂ b a₃ h h')⟩
  have hr1 := row a₁
  have hr2 := row a₂
  have hr3 := row a₃
  have hc1 := col b₁
  have hc2 := col b₂
  have hc3 := col b₃
  by_cases h11 : R a₁ b₁
  · have h12 : ¬R a₁ b₂ := hr1.1 h11
    have h13 : ¬R a₁ b₃ := hr1.2.1 h11
    have h21 : ¬R a₂ b₁ := hc1.1 h11
    have h31 : ¬R a₃ b₁ := hc1.2.1 h11
    rcases avoid_matching_22 R a₂ a₃ b₂ b₃ ha23 hb23 hrow hcol with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨h13, h.2, h21, h31, h.1, h12⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨h12, h.2, h21, h31, h.1, h13⟩))
  · by_cases h12 : R a₁ b₂
    · have h13 : ¬R a₁ b₃ := hr1.2.2 h12
      have h22 : ¬R a₂ b₂ := hc2.1 h12
      have h32 : ¬R a₃ b₂ := hc2.2.1 h12
      rcases avoid_matching_22 R a₂ a₃ b₁ b₃ ha23 hb13 hrow hcol with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨h13, h.2, h22, h32, h.1, h11⟩))))
      · exact Or.inl ⟨h11, h.2, h22, h32, h.1, h13⟩
    · by_cases h13 : R a₁ b₃
      · have h23 : ¬R a₂ b₃ := hc3.1 h13
        have h33 : ¬R a₃ b₃ := hc3.2.1 h13
        rcases avoid_matching_22 R a₂ a₃ b₁ b₂ ha23 hb12 hrow hcol with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨h12, h.2, h23, h33, h.1, h11⟩)))
        · exact Or.inr (Or.inl ⟨h11, h.2, h23, h33, h.1, h12⟩)
      · by_cases h21 : R a₂ b₁
        · have h22 : ¬R a₂ b₂ := hr2.1 h21
          have h23 : ¬R a₂ b₃ := hr2.2.1 h21
          have h31 : ¬R a₃ b₁ := hc1.2.2 h21
          by_cases h32 : R a₃ b₂
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨h12, h22, h23, hr3.2.2 h32, h31, h11⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨h13, h23, h22, h32, h31, h11⟩))))
        · by_cases h31 : R a₃ b₁
          · have h32 : ¬R a₃ b₂ := hr3.1 h31
            have h33 : ¬R a₃ b₃ := hr3.2.1 h31
            by_cases h22 : R a₂ b₂
            · exact Or.inr (Or.inl
                ⟨h11, h21, hr2.2.2 h22, h33, h32, h12⟩)
            · exact Or.inl ⟨h11, h21, h22, h32, h33, h13⟩
          · rcases avoid_matching_22 R a₂ a₃ b₂ b₃ ha23 hb23 hrow hcol with h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨h13, h.2, h21, h31, h.1, h12⟩))))
            · exact Or.inr (Or.inr (Or.inl ⟨h12, h.2, h21, h31, h.1, h13⟩))

omit [Fintype V] in
private lemma representatives_walk_three (d : V → V → ℕ) (p : V → Bool)
    (R₀ R₁ : Finset V)
    (hsym : ∀ a b, d a b = d b a) (hdiag : ∀ a, d a a = 0)
    (hpar : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    (hdiam : ∀ a b, d a b ≤ 3)
    (hthree : ∀ a b c, d a b = 3 → d a c = 3 → d b c = 0)
    (hsep₀ : phaseSeparated d R₀) (hsep₁ : phaseSeparated d R₁)
    (hp₀ : ∀ a ∈ R₀, p a = false) (hp₁ : ∀ a ∈ R₁, p a = true)
    (hc₀ : R₀.card ≤ 3) (hc₁ : R₁.card ≤ 3) (hne : (R₀ ∪ R₁).Nonempty) :
    ∃ a l, (∀ x ∈ R₀ ∪ R₁, x ∈ a :: l) ∧
      pathCost (fun u v => (d u v : ℝ)) a l a ≤ 6 := by
  classical
  let bad : V → V → Prop := fun a b => d a b = 3 ∧ a ∈ R₀ ∧ b ∈ R₁
  have hbadrow : ∀ a b c, bad a b → bad a c → b = c := by
    intro a b c hab hac
    rcases hab with ⟨hab, _, hb⟩
    rcases hac with ⟨hac, _, hc⟩
    by_contra hbc
    have hp := hsep₁ b hb c hc hbc
    rw [hthree a b c hab hac] at hp
    omega
  have hbadcol : ∀ a b c, bad a b → bad c b → a = c := by
    intro a b c hab hcb
    rcases hab with ⟨hab, ha, _⟩
    rcases hcb with ⟨hcb, hc, _⟩
    by_contra hac
    have hp := hsep₀ a ha c hc hac
    have hz := hthree b a c (hsym b a ▸ hab) (hsym b c ▸ hcb)
    rw [hz] at hp
    omega
  have same₀ {a b : V} (ha : a ∈ R₀) (hb : b ∈ R₀) (hab : a ≠ b) : d a b = 2 :=
    same_phase_cost_two hpar hdiam ((hp₀ a ha).trans (hp₀ b hb).symm)
      (hsep₀ a ha b hb hab)
  have same₁ {a b : V} (ha : a ∈ R₁) (hb : b ∈ R₁) (hab : a ≠ b) : d a b = 2 :=
    same_phase_cost_two hpar hdiam ((hp₁ a ha).trans (hp₁ b hb).symm)
      (hsep₁ a ha b hb hab)
  have cross₁ {a b : V} (ha : a ∈ R₀) (hb : b ∈ R₁) (h : ¬bad a b) : d a b = 1 := by
    apply opposite_phase_cost_one hpar hdiam
    · rw [hp₀ a ha, hp₁ b hb]
      decide
    · exact fun h3 => h ⟨h3, ha, hb⟩
  have hcards :
      (R₀.card = 0 ∨ R₀.card = 1 ∨ R₀.card = 2 ∨ R₀.card = 3) ∧
      (R₁.card = 0 ∨ R₁.card = 1 ∨ R₁.card = 2 ∨ R₁.card = 3) := by
    omega
  rcases hcards with ⟨h0 | h0 | h0 | h0, h1 | h1 | h1 | h1⟩
  · rw [Finset.card_eq_zero.mp h0, Finset.card_eq_zero.mp h1] at hne
    simp at hne
  · rw [Finset.card_eq_zero.mp h0]
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨b, [], ?_, ?_⟩
    · simp
    · simp [pathCost, hdiag]
  · rw [Finset.card_eq_zero.mp h0]
    obtain ⟨b₁, b₂, hb12, rfl⟩ := Finset.card_eq_two.mp h1
    refine ⟨b₁, [b₂], ?_, ?_⟩
    · simp
    · simp only [pathCost]
      rw [same₁ (by simp) (by simp) hb12, hsym b₂ b₁,
        same₁ (by simp) (by simp) hb12]
      norm_num

  · rw [Finset.card_eq_zero.mp h0]
    obtain ⟨b₁, b₂, b₃, hb12, hb13, hb23, rfl⟩ := Finset.card_eq_three.mp h1
    refine ⟨b₁, [b₂, b₃], ?_, ?_⟩
    · simp
    · simp only [pathCost]
      rw [same₁ (by simp) (by simp) hb12, same₁ (by simp) (by simp) hb23,
        hsym b₃ b₁, same₁ (by simp) (by simp) hb13]
      norm_num
  · rw [Finset.card_eq_zero.mp h1]
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h0
    refine ⟨a, [], ?_, ?_⟩
    · simp
    · simp [pathCost, hdiag]
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h0
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨a, [b], ?_, ?_⟩
    · simp
    · simp only [pathCost]
      have hd := hdiam a b
      rw [hsym b a]
      norm_num
      exact_mod_cast (Nat.add_le_add hd hd)
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h0
    obtain ⟨b₁, b₂, hb12, rfl⟩ := Finset.card_eq_two.mp h1
    have hs : d a b₁ + d a b₂ ≤ 4 := by
      have hap₁ : p a ≠ p b₁ := by rw [hp₀ a (by simp), hp₁ b₁ (by simp)]; decide
      have hap₂ : p a ≠ p b₂ := by rw [hp₀ a (by simp), hp₁ b₂ (by simp)]; decide
      rcases opposite_phase_cost hpar hdiam hap₁ with h₁ | h₁ <;>
        rcases opposite_phase_cost hpar hdiam hap₂ with h₂ | h₂
      all_goals try omega
      have hz := hthree a b₁ b₂ h₁ h₂
      have hp := hsep₁ b₁ (by simp) b₂ (by simp) hb12
      omega
    refine ⟨b₁, [a, b₂], ?_, ?_⟩
    · simp
    · simp only [pathCost]
      have hb21 : d b₂ b₁ = 2 := same₁ (by simp) (by simp) hb12.symm
      rw [hsym b₁ a, hb21]
      norm_num
      norm_cast
      omega
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h0
    obtain ⟨b₁, b₂, b₃, hb12, hb13, hb23, rfl⟩ := Finset.card_eq_three.mp h1
    rcases avoid_matching_31 (fun (b a : V) => bad a b) b₁ b₂ b₃ a hb12 hb13 hb23
      (fun b a c => hbadrow a b c) with h | h | h
    · refine ⟨b₁, [a, b₂, b₃], ?_, ?_⟩
      · simp
      · simp only [pathCost]
        rw [hsym b₁ a, cross₁ (by simp) (by simp) h.1,
          cross₁ (by simp) (by simp) h.2, same₁ (by simp) (by simp) hb23,
          hsym b₃ b₁, same₁ (by simp) (by simp) hb13]
        norm_num
    · refine ⟨b₁, [a, b₃, b₂], ?_, ?_⟩
      · simp
      · simp only [pathCost]
        rw [hsym b₁ a, cross₁ (by simp) (by simp) h.1,
          cross₁ (by simp) (by simp) h.2, hsym b₃ b₂,
          same₁ (by simp) (by simp) hb23, hsym b₂ b₁,
          same₁ (by simp) (by simp) hb12]
        norm_num
    · refine ⟨b₂, [a, b₃, b₁], ?_, ?_⟩
      · simp
      · simp only [pathCost]
        rw [hsym b₂ a, cross₁ (by simp) (by simp) h.1,
          cross₁ (by simp) (by simp) h.2, hsym b₃ b₁,
          same₁ (by simp) (by simp) hb13, same₁ (by simp) (by simp) hb12]
        norm_num
  · rw [Finset.card_eq_zero.mp h1]
    obtain ⟨a₁, a₂, ha12, rfl⟩ := Finset.card_eq_two.mp h0
    refine ⟨a₁, [a₂], ?_, ?_⟩
    · simp
    · simp only [pathCost]
      rw [same₀ (by simp) (by simp) ha12, hsym a₂ a₁,
        same₀ (by simp) (by simp) ha12]
      norm_num
  · obtain ⟨a₁, a₂, ha12, rfl⟩ := Finset.card_eq_two.mp h0
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1
    have hs : d a₁ b + d a₂ b ≤ 4 := by
      have hpa₁ : p a₁ ≠ p b := by rw [hp₀ a₁ (by simp), hp₁ b (by simp)]; decide
      have hpa₂ : p a₂ ≠ p b := by rw [hp₀ a₂ (by simp), hp₁ b (by simp)]; decide
      rcases opposite_phase_cost hpar hdiam hpa₁ with h₁ | h₁ <;>
        rcases opposite_phase_cost hpar hdiam hpa₂ with h₂ | h₂
      all_goals try omega
      have hz := hthree b a₁ a₂ (hsym b a₁ ▸ h₁) (hsym b a₂ ▸ h₂)
      have hp := hsep₀ a₁ (by simp) a₂ (by simp) ha12
      omega
    refine ⟨a₁, [b, a₂], ?_, ?_⟩
    · simp
    · simp only [pathCost]
      have ha21 : d a₂ a₁ = 2 := same₀ (by simp) (by simp) ha12.symm
      rw [hsym b a₂, ha21]
      norm_num
      norm_cast
      omega
  · obtain ⟨a₁, a₂, ha12, rfl⟩ := Finset.card_eq_two.mp h0
    obtain ⟨b₁, b₂, hb12, rfl⟩ := Finset.card_eq_two.mp h1
    rcases avoid_matching_22 bad a₁ a₂ b₁ b₂ ha12 hb12 hbadrow hbadcol with h | h
    · refine ⟨a₁, [a₂, b₁, b₂], ?_, ?_⟩
      · simp
      · simp only [pathCost]
        rw [same₀ (by simp) (by simp) ha12,
          cross₁ (by simp) (by simp) h.1, same₁ (by simp) (by simp) hb12,
          hsym b₂ a₁, cross₁ (by simp) (by simp) h.2]
        norm_num
    · refine ⟨a₁, [a₂, b₂, b₁], ?_, ?_⟩
      · simp
      · simp only [pathCost]
        rw [same₀ (by simp) (by simp) ha12,
          cross₁ (by simp) (by simp) h.1, hsym b₂ b₁,
          same₁ (by simp) (by simp) hb12, hsym b₁ a₁,
          cross₁ (by simp) (by simp) h.2]
        norm_num
  · obtain ⟨a₁, a₂, ha12, rfl⟩ := Finset.card_eq_two.mp h0
    obtain ⟨b₁, b₂, b₃, hb12, hb13, hb23, rfl⟩ := Finset.card_eq_three.mp h1
    rcases avoid_matching_32 (fun (b a : V) => bad a b) b₁ b₂ b₃ a₁ a₂
      hb12 hb13 hb23 ha12 (fun b a c => hbadcol a b c)
      (fun b a c => hbadrow a b c) with h | h | h | h | h | h
    · refine ⟨b₁, [a₁, b₂, a₂, b₃], by simp, ?_⟩
      simp only [pathCost]
      rw [hsym b₁ a₁, cross₁ (by simp) (by simp) h.1,
        cross₁ (by simp) (by simp) h.2.1, hsym b₂ a₂,
        cross₁ (by simp) (by simp) h.2.2.1,
        cross₁ (by simp) (by simp) h.2.2.2, hsym b₃ b₁,
        same₁ (by simp) (by simp) hb13]
      norm_num
    · refine ⟨b₁, [a₂, b₂, a₁, b₃], by simp, ?_⟩
      simp only [pathCost]
      rw [hsym b₁ a₂, cross₁ (by simp) (by simp) h.1,
        cross₁ (by simp) (by simp) h.2.1, hsym b₂ a₁,
        cross₁ (by simp) (by simp) h.2.2.1,
        cross₁ (by simp) (by simp) h.2.2.2, hsym b₃ b₁,
        same₁ (by simp) (by simp) hb13]
      norm_num
    · refine ⟨b₁, [a₁, b₃, a₂, b₂], by simp, ?_⟩
      simp only [pathCost]
      rw [hsym b₁ a₁, cross₁ (by simp) (by simp) h.1,
        cross₁ (by simp) (by simp) h.2.1, hsym b₃ a₂,
        cross₁ (by simp) (by simp) h.2.2.1,
        cross₁ (by simp) (by simp) h.2.2.2, hsym b₂ b₁,
        same₁ (by simp) (by simp) hb12]
      norm_num
    · refine ⟨b₁, [a₂, b₃, a₁, b₂], by simp, ?_⟩
      simp only [pathCost]
      rw [hsym b₁ a₂, cross₁ (by simp) (by simp) h.1,
        cross₁ (by simp) (by simp) h.2.1, hsym b₃ a₁,
        cross₁ (by simp) (by simp) h.2.2.1,
        cross₁ (by simp) (by simp) h.2.2.2, hsym b₂ b₁,
        same₁ (by simp) (by simp) hb12]
      norm_num
    · refine ⟨b₂, [a₁, b₁, a₂, b₃], by simp, ?_⟩
      simp only [pathCost]
      rw [hsym b₂ a₁, cross₁ (by simp) (by simp) h.1,
        cross₁ (by simp) (by simp) h.2.1, hsym b₁ a₂,
        cross₁ (by simp) (by simp) h.2.2.1,
        cross₁ (by simp) (by simp) h.2.2.2, hsym b₃ b₂,
        same₁ (by simp) (by simp) hb23]
      norm_num
    · refine ⟨b₂, [a₂, b₁, a₁, b₃], by simp, ?_⟩
      simp only [pathCost]
      rw [hsym b₂ a₂, cross₁ (by simp) (by simp) h.1,
        cross₁ (by simp) (by simp) h.2.1, hsym b₁ a₁,
        cross₁ (by simp) (by simp) h.2.2.1,
        cross₁ (by simp) (by simp) h.2.2.2, hsym b₃ b₂,
        same₁ (by simp) (by simp) hb23]
      norm_num
  · rw [Finset.card_eq_zero.mp h1]
    obtain ⟨a₁, a₂, a₃, ha12, ha13, ha23, rfl⟩ := Finset.card_eq_three.mp h0
    refine ⟨a₁, [a₂, a₃], by simp, ?_⟩
    simp only [pathCost]
    rw [same₀ (by simp) (by simp) ha12, same₀ (by simp) (by simp) ha23,
      hsym a₃ a₁, same₀ (by simp) (by simp) ha13]
    norm_num
  · obtain ⟨a₁, a₂, a₃, ha12, ha13, ha23, rfl⟩ := Finset.card_eq_three.mp h0
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1
    rcases avoid_matching_31 bad a₁ a₂ a₃ b ha12 ha13 ha23 hbadcol with h | h | h
    · refine ⟨a₁, [b, a₂, a₃], by simp, ?_⟩
      simp only [pathCost]
      rw [cross₁ (by simp) (by simp) h.1, hsym b a₂,
        cross₁ (by simp) (by simp) h.2, same₀ (by simp) (by simp) ha23,
        hsym a₃ a₁, same₀ (by simp) (by simp) ha13]
      norm_num
    · refine ⟨a₁, [b, a₃, a₂], by simp, ?_⟩
      simp only [pathCost]
      rw [cross₁ (by simp) (by simp) h.1, hsym b a₃,
        cross₁ (by simp) (by simp) h.2, hsym a₃ a₂,
        same₀ (by simp) (by simp) ha23, hsym a₂ a₁,
        same₀ (by simp) (by simp) ha12]
      norm_num
    · refine ⟨a₂, [b, a₃, a₁], by simp, ?_⟩
      simp only [pathCost]
      rw [cross₁ (by simp) (by simp) h.1, hsym b a₃,
        cross₁ (by simp) (by simp) h.2, hsym a₃ a₁,
        same₀ (by simp) (by simp) ha13, same₀ (by simp) (by simp) ha12]
      norm_num
  · obtain ⟨a₁, a₂, a₃, ha12, ha13, ha23, rfl⟩ := Finset.card_eq_three.mp h0
    obtain ⟨b₁, b₂, hb12, rfl⟩ := Finset.card_eq_two.mp h1
    rcases avoid_matching_32 bad a₁ a₂ a₃ b₁ b₂ ha12 ha13 ha23 hb12 hbadrow hbadcol with
      h | h | h | h | h | h
    · refine ⟨a₁, [b₁, a₂, b₂, a₃], by simp, ?_⟩
      simp only [pathCost]
      rw [cross₁ (by simp) (by simp) h.1, hsym b₁ a₂,
        cross₁ (by simp) (by simp) h.2.1,
        cross₁ (by simp) (by simp) h.2.2.1, hsym b₂ a₃,
        cross₁ (by simp) (by simp) h.2.2.2, hsym a₃ a₁,
        same₀ (by simp) (by simp) ha13]
      norm_num
    · refine ⟨a₁, [b₂, a₂, b₁, a₃], by simp, ?_⟩
      simp only [pathCost]
      rw [cross₁ (by simp) (by simp) h.1, hsym b₂ a₂,
        cross₁ (by simp) (by simp) h.2.1,
        cross₁ (by simp) (by simp) h.2.2.1, hsym b₁ a₃,
        cross₁ (by simp) (by simp) h.2.2.2, hsym a₃ a₁,
        same₀ (by simp) (by simp) ha13]
      norm_num
    · refine ⟨a₁, [b₁, a₃, b₂, a₂], by simp, ?_⟩
      simp only [pathCost]
      rw [cross₁ (by simp) (by simp) h.1, hsym b₁ a₃,
        cross₁ (by simp) (by simp) h.2.1,
        cross₁ (by simp) (by simp) h.2.2.1, hsym b₂ a₂,
        cross₁ (by simp) (by simp) h.2.2.2, hsym a₂ a₁,
        same₀ (by simp) (by simp) ha12]
      norm_num
    · refine ⟨a₁, [b₂, a₃, b₁, a₂], by simp, ?_⟩
      simp only [pathCost]
      rw [cross₁ (by simp) (by simp) h.1, hsym b₂ a₃,
        cross₁ (by simp) (by simp) h.2.1,
        cross₁ (by simp) (by simp) h.2.2.1, hsym b₁ a₂,
        cross₁ (by simp) (by simp) h.2.2.2, hsym a₂ a₁,
        same₀ (by simp) (by simp) ha12]
      norm_num
    · refine ⟨a₂, [b₁, a₁, b₂, a₃], by simp, ?_⟩
      simp only [pathCost]
      rw [cross₁ (by simp) (by simp) h.1, hsym b₁ a₁,
        cross₁ (by simp) (by simp) h.2.1,
        cross₁ (by simp) (by simp) h.2.2.1, hsym b₂ a₃,
        cross₁ (by simp) (by simp) h.2.2.2, hsym a₃ a₂,
        same₀ (by simp) (by simp) ha23]
      norm_num
    · refine ⟨a₂, [b₂, a₁, b₁, a₃], by simp, ?_⟩
      simp only [pathCost]
      rw [cross₁ (by simp) (by simp) h.1, hsym b₂ a₁,
        cross₁ (by simp) (by simp) h.2.1,
        cross₁ (by simp) (by simp) h.2.2.1, hsym b₁ a₃,
        cross₁ (by simp) (by simp) h.2.2.2, hsym a₃ a₂,
        same₀ (by simp) (by simp) ha23]
      norm_num
  · obtain ⟨a₁, a₂, a₃, ha12, ha13, ha23, rfl⟩ := Finset.card_eq_three.mp h0
    obtain ⟨b₁, b₂, b₃, hb12, hb13, hb23, rfl⟩ := Finset.card_eq_three.mp h1
    rcases avoid_matching_33 bad a₁ a₂ a₃ b₁ b₂ b₃ ha12 ha13 ha23 hb12 hb13 hb23
      hbadrow hbadcol with h | h | h | h | h | h
    · refine ⟨a₁, [b₁, a₂, b₂, a₃, b₃], by simp, ?_⟩
      simp only [pathCost]
      rw [cross₁ (by simp) (by simp) h.1, hsym b₁ a₂,
        cross₁ (by simp) (by simp) h.2.1,
        cross₁ (by simp) (by simp) h.2.2.1, hsym b₂ a₃,
        cross₁ (by simp) (by simp) h.2.2.2.1,
        cross₁ (by simp) (by simp) h.2.2.2.2.1, hsym b₃ a₁,
        cross₁ (by simp) (by simp) h.2.2.2.2.2]
      norm_num
    · refine ⟨a₁, [b₁, a₂, b₃, a₃, b₂], by simp, ?_⟩
      simp only [pathCost]
      rw [cross₁ (by simp) (by simp) h.1, hsym b₁ a₂,
        cross₁ (by simp) (by simp) h.2.1,
        cross₁ (by simp) (by simp) h.2.2.1, hsym b₃ a₃,
        cross₁ (by simp) (by simp) h.2.2.2.1,
        cross₁ (by simp) (by simp) h.2.2.2.2.1, hsym b₂ a₁,
        cross₁ (by simp) (by simp) h.2.2.2.2.2]
      norm_num
    · refine ⟨a₁, [b₂, a₂, b₁, a₃, b₃], by simp, ?_⟩
      simp only [pathCost]
      rw [cross₁ (by simp) (by simp) h.1, hsym b₂ a₂,
        cross₁ (by simp) (by simp) h.2.1,
        cross₁ (by simp) (by simp) h.2.2.1, hsym b₁ a₃,
        cross₁ (by simp) (by simp) h.2.2.2.1,
        cross₁ (by simp) (by simp) h.2.2.2.2.1, hsym b₃ a₁,
        cross₁ (by simp) (by simp) h.2.2.2.2.2]
      norm_num
    · refine ⟨a₁, [b₂, a₂, b₃, a₃, b₁], by simp, ?_⟩
      simp only [pathCost]
      rw [cross₁ (by simp) (by simp) h.1, hsym b₂ a₂,
        cross₁ (by simp) (by simp) h.2.1,
        cross₁ (by simp) (by simp) h.2.2.1, hsym b₃ a₃,
        cross₁ (by simp) (by simp) h.2.2.2.1,
        cross₁ (by simp) (by simp) h.2.2.2.2.1, hsym b₁ a₁,
        cross₁ (by simp) (by simp) h.2.2.2.2.2]
      norm_num
    · refine ⟨a₁, [b₃, a₂, b₁, a₃, b₂], by simp, ?_⟩
      simp only [pathCost]
      rw [cross₁ (by simp) (by simp) h.1, hsym b₃ a₂,
        cross₁ (by simp) (by simp) h.2.1,
        cross₁ (by simp) (by simp) h.2.2.1, hsym b₁ a₃,
        cross₁ (by simp) (by simp) h.2.2.2.1,
        cross₁ (by simp) (by simp) h.2.2.2.2.1, hsym b₂ a₁,
        cross₁ (by simp) (by simp) h.2.2.2.2.2]
      norm_num
    · refine ⟨a₁, [b₃, a₂, b₂, a₃, b₁], by simp, ?_⟩
      simp only [pathCost]
      rw [cross₁ (by simp) (by simp) h.1, hsym b₃ a₂,
        cross₁ (by simp) (by simp) h.2.1,
        cross₁ (by simp) (by simp) h.2.2.1, hsym b₂ a₃,
        cross₁ (by simp) (by simp) h.2.2.2.1,
        cross₁ (by simp) (by simp) h.2.2.2.2.1, hsym b₁ a₁,
        cross₁ (by simp) (by simp) h.2.2.2.2.2]
      norm_num

omit [Fintype V] in
private lemma representatives_walk_two (d : V → V → ℕ) (p : V → Bool)
    (R₀ R₁ : Finset V)
    (hsym : ∀ a b, d a b = d b a) (hdiag : ∀ a, d a a = 0)
    (hpar : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    (hdiam : ∀ a b, d a b ≤ 2)
    (hsep₀ : phaseSeparated d R₀) (hsep₁ : phaseSeparated d R₁)
    (hp₀ : ∀ a ∈ R₀, p a = false) (hp₁ : ∀ a ∈ R₁, p a = true)
    (hc₀ : R₀.card ≤ 2) (hc₁ : R₁.card ≤ 2) (hne : (R₀ ∪ R₁).Nonempty) :
    ∃ a l, (∀ x ∈ R₀ ∪ R₁, x ∈ a :: l) ∧
      pathCost (fun u v => (d u v : ℝ)) a l a ≤ 4 := by
  classical
  have hd3 : ∀ a b, d a b ≤ 3 := fun a b => (hdiam a b).trans (by omega)
  have same₀ {a b : V} (ha : a ∈ R₀) (hb : b ∈ R₀) (hab : a ≠ b) : d a b = 2 :=
    same_phase_cost_two hpar hd3 ((hp₀ a ha).trans (hp₀ b hb).symm) (hsep₀ a ha b hb hab)
  have same₁ {a b : V} (ha : a ∈ R₁) (hb : b ∈ R₁) (hab : a ≠ b) : d a b = 2 :=
    same_phase_cost_two hpar hd3 ((hp₁ a ha).trans (hp₁ b hb).symm) (hsep₁ a ha b hb hab)
  have cross {a b : V} (ha : a ∈ R₀) (hb : b ∈ R₁) : d a b = 1 := by
    have hm := hpar a b
    rw [hp₀ a ha, hp₁ b hb, if_neg (by decide)] at hm
    have hd := hdiam a b
    omega
  have hcards :
      (R₀.card = 0 ∨ R₀.card = 1 ∨ R₀.card = 2) ∧
      (R₁.card = 0 ∨ R₁.card = 1 ∨ R₁.card = 2) := by omega
  rcases hcards with ⟨h0 | h0 | h0, h1 | h1 | h1⟩
  · rw [Finset.card_eq_zero.mp h0, Finset.card_eq_zero.mp h1] at hne
    simp at hne
  · rw [Finset.card_eq_zero.mp h0]
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1
    exact ⟨b, [], by simp, by simp [pathCost, hdiag]⟩
  · rw [Finset.card_eq_zero.mp h0]
    obtain ⟨b₁, b₂, hb, rfl⟩ := Finset.card_eq_two.mp h1
    refine ⟨b₁, [b₂], by simp, ?_⟩
    simp only [pathCost]
    rw [same₁ (by simp) (by simp) hb, hsym b₂ b₁, same₁ (by simp) (by simp) hb]
    norm_num
  · rw [Finset.card_eq_zero.mp h1]
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h0
    exact ⟨a, [], by simp, by simp [pathCost, hdiag]⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h0
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨a, [b], by simp, ?_⟩
    have hab : d a b = 1 := cross (by simp) (by simp)
    have hba : d b a = 1 := by rw [hsym]; exact hab
    simp [pathCost, hab, hba]
    norm_num
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h0
    obtain ⟨b₁, b₂, hb, rfl⟩ := Finset.card_eq_two.mp h1
    refine ⟨b₁, [a, b₂], by simp, ?_⟩
    simp only [pathCost]
    rw [hsym b₁ a, cross (by simp) (by simp), cross (by simp) (by simp),
      hsym b₂ b₁, same₁ (by simp) (by simp) hb]
    norm_num
  · rw [Finset.card_eq_zero.mp h1]
    obtain ⟨a₁, a₂, ha, rfl⟩ := Finset.card_eq_two.mp h0
    refine ⟨a₁, [a₂], by simp, ?_⟩
    simp only [pathCost]
    rw [same₀ (by simp) (by simp) ha, hsym a₂ a₁, same₀ (by simp) (by simp) ha]
    norm_num
  · obtain ⟨a₁, a₂, ha, rfl⟩ := Finset.card_eq_two.mp h0
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨a₁, [b, a₂], by simp, ?_⟩
    simp only [pathCost]
    rw [cross (by simp) (by simp), hsym b a₂, cross (by simp) (by simp),
      hsym a₂ a₁, same₀ (by simp) (by simp) ha]
    norm_num
  · obtain ⟨a₁, a₂, ha, rfl⟩ := Finset.card_eq_two.mp h0
    obtain ⟨b₁, b₂, hb, rfl⟩ := Finset.card_eq_two.mp h1
    refine ⟨a₁, [b₁, a₂, b₂], by simp, ?_⟩
    simp only [pathCost]
    rw [cross (by simp) (by simp), hsym b₁ a₂, cross (by simp) (by simp),
      cross (by simp) (by simp), hsym b₂ a₁, cross (by simp) (by simp)]
    norm_num

omit [Fintype V] in
private lemma representatives_walk_one (d : V → V → ℕ)
    (R₀ R₁ : Finset V)
    (hsym : ∀ a b, d a b = d b a) (hdiag : ∀ a, d a a = 0)
    (hdiam : ∀ a b, d a b ≤ 1)
    (hc₀ : R₀.card ≤ 1) (hc₁ : R₁.card ≤ 1) (hne : (R₀ ∪ R₁).Nonempty) :
    ∃ a l, (∀ x ∈ R₀ ∪ R₁, x ∈ a :: l) ∧
      pathCost (fun u v => (d u v : ℝ)) a l a ≤ 2 := by
  classical
  have hcards : (R₀.card = 0 ∨ R₀.card = 1) ∧ (R₁.card = 0 ∨ R₁.card = 1) := by omega
  rcases hcards with ⟨h0 | h0, h1 | h1⟩
  · rw [Finset.card_eq_zero.mp h0, Finset.card_eq_zero.mp h1] at hne
    simp at hne
  · rw [Finset.card_eq_zero.mp h0]
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1
    exact ⟨b, [], by simp, by simp [pathCost, hdiag]⟩
  · rw [Finset.card_eq_zero.mp h1]
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h0
    exact ⟨a, [], by simp, by simp [pathCost, hdiag]⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h0
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨a, [b], by simp, ?_⟩
    simp only [pathCost]
    have hd := hdiam a b
    rw [hsym b a]
    norm_num
    exact_mod_cast Nat.add_le_add hd hd

/-- A bounded two-phase pseudometric has a short closed walk through all zero classes. -/
theorem phase_walk {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (d : V → V → ℕ) (p : V → Bool) (t : ℕ)
    (ht0 : 1 ≤ t) (ht3 : t ≤ 3)
    (hsym : ∀ a b, d a b = d b a) (hdiag : ∀ a, d a a = 0)
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (hpar : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    (hdiam : ∀ a b, d a b ≤ t)
    (hcap : ∀ b : Bool, ∀ A : Finset V,
      (∀ a ∈ A, p a = b) →
      (∀ a ∈ A, ∀ v ∈ A, a ≠ v → 0 < d a v) → A.card ≤ t)
    (hthree : ∀ a b c, d a b = 3 → d a c = 3 → d b c = 0) :
    ∃ a l, (∀ x, ∃ y ∈ a :: l, d x y = 0) ∧
      pathCost (fun u v => (d u v : ℝ)) a l a ≤ 2 * (t : ℝ) := by
  classical
  obtain ⟨R₀, hsep₀, hp₀, hcover₀⟩ :=
    exists_phase_representatives d p false hsym hdiag
  obtain ⟨R₁, hsep₁, hp₁, hcover₁⟩ :=
    exists_phase_representatives d p true hsym hdiag
  have hc₀ : R₀.card ≤ t := hcap false R₀ hp₀ hsep₀
  have hc₁ : R₁.card ≤ t := hcap true R₁ hp₁ hsep₁
  have hcover : ∀ x, ∃ r ∈ R₀ ∪ R₁, d x r = 0 := by
    intro x
    cases hx : p x
    · obtain ⟨r, hr, hz⟩ := hcover₀ x hx
      exact ⟨r, Finset.mem_union_left R₁ hr, hz⟩
    · obtain ⟨r, hr, hz⟩ := hcover₁ x hx
      exact ⟨r, Finset.mem_union_right R₀ hr, hz⟩
  have hne : (R₀ ∪ R₁).Nonempty := by
    let x : V := Classical.choice inferInstance
    obtain ⟨r, hr, _⟩ := hcover x
    exact ⟨r, hr⟩
  have finish {a : V} {l : List V}
      (hvisit : ∀ x ∈ R₀ ∪ R₁, x ∈ a :: l) :
      ∀ x, ∃ y ∈ a :: l, d x y = 0 := by
    intro x
    obtain ⟨r, hr, hz⟩ := hcover x
    have hb := htri x x r
    exact ⟨r, hvisit r hr, by have := hdiag x; omega⟩
  have ht : t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases ht with rfl | rfl | rfl
  · obtain ⟨a, l, hvisit, hcost⟩ :=
      representatives_walk_one d R₀ R₁ hsym hdiag hdiam hc₀ hc₁ hne
    exact ⟨a, l, finish hvisit, by norm_num at hcost ⊢; exact hcost⟩
  · obtain ⟨a, l, hvisit, hcost⟩ :=
      representatives_walk_two d p R₀ R₁ hsym hdiag hpar hdiam
        hsep₀ hsep₁ hp₀ hp₁ hc₀ hc₁ hne
    exact ⟨a, l, finish hvisit, by norm_num at hcost ⊢; exact hcost⟩
  · obtain ⟨a, l, hvisit, hcost⟩ :=
      representatives_walk_three d p R₀ R₁ hsym hdiag hpar hdiam hthree
        hsep₀ hsep₁ hp₀ hp₁ hc₀ hc₁ hne
    exact ⟨a, l, finish hvisit, by norm_num at hcost ⊢; exact hcost⟩

#print axioms phase_walk

end FractionalCuts
