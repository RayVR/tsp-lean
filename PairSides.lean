import PairFold

/-!
# Choice of the two other edges at one end of a parallel pair

The names of the two other edges specify the marked pair.
Its separation agrees with one of two specified separations in each even row.
-/

namespace RailBridge.Paired
open Finset

variable {E : Type} [DecidableEq E]

structure Side (U : Finset E) (r s a b i j : E) : Prop where
  edges : U = {a,b,r,s}
  ab : a ≠ b
  ar : a ≠ r
  as' : a ≠ s
  br : b ≠ r
  bs : b ≠ s
  mark : {i,j} = ({a,b} : Finset E) ∨ {i,j} = ({r,s} : Finset E) ∨
    {i,j} = ({a,r} : Finset E) ∨ {i,j} = ({b,s} : Finset E)

end RailBridge.Paired

/-!
# Sequence of the two other edges

Remove `r` and `s` from the set `U` of four elements.
This gives two different elements.
Put these two elements in a sequence that satisfies `Side.mark` for `i` and `j`.
-/

namespace RailBridge.Paired
open Finset
variable {E : Type} [DecidableEq E] {U : Finset E} {r s i j : E}

private theorem pair_cases {x y : E}
    (hi : i ∈ ({x, y, r, s} : Finset E)) (hj : j ∈ ({x, y, r, s} : Finset E)) (hij : i ≠ j) :
    ({i, j} = ({x, y} : Finset E) ∨ {i, j} = ({r, s} : Finset E) ∨
      {i, j} = ({x, r} : Finset E) ∨ {i, j} = ({y, s} : Finset E)) ∨
    ({i, j} = ({y, r} : Finset E) ∨ {i, j} = ({x, s} : Finset E)) := by
  simp only [mem_insert, mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hij
    | simp
    | (rw [pair_comm]; simp)

theorem choose_side (hc : U.card = 4) (hrs : r ≠ s) (hr : r ∈ U) (hs : s ∈ U)
    (hi : i ∈ U) (hj : j ∈ U) (hij : i ≠ j) : ∃ a b, Side U r s a b i j := by
  have hsub : ({r, s} : Finset E) ⊆ U := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact hr
    · exact hs
  have hcard : (U \ {r, s}).card = 2 := by
    have hadd := card_sdiff_add_card_eq_card hsub
    rw [card_pair hrs, hc] at hadd
    omega
  obtain ⟨x, y, hxy, hrem⟩ := card_eq_two.mp hcard
  have hmem : ∀ e, e ∈ ({x, y} : Finset E) → e ∈ U ∧ e ≠ r ∧ e ≠ s := by
    intro e he
    rw [← hrem, mem_sdiff, mem_insert, mem_singleton, not_or] at he
    exact he
  obtain ⟨_, hxr, hxs⟩ := hmem x (by simp)
  obtain ⟨_, hyr, hys⟩ := hmem y (by simp)
  have hU : U = {x, y, r, s} := by
    rw [← sdiff_union_of_subset hsub, hrem]
    ext e
    simp [or_comm, or_left_comm, or_assoc]
  rcases pair_cases (hU ▸ hi) (hU ▸ hj) hij with hmark | hmark
  · exact ⟨x, y, hU, hxy, hxr, hxs, hyr, hys, hmark⟩
  · refine ⟨y, x, ?_, hxy.symm, hyr, hys, hxr, hxs, ?_⟩
    · rw [hU, insert_comm]
    · rcases hmark with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))

#print axioms choose_side

end RailBridge.Paired

/-!
# Edges of a merged vertex pair

The merge of two vertices with two edges between them joins the other two edges of each vertex.
The two edges from one vertex are different from the two edges from the other vertex.
An edge between the two vertices occurs only in the two stars.
-/

namespace RailBridge.Paired
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u v : V} {r s : E}
variable {a b c d i j k l : E}

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem side_sdiff {U W : Finset E}
    (hp : U ∩ W = {r, s}) (hs : Side U r s a b i j) :
    U \ W = {a, b} := by
  ext e
  have hmem : e ∈ U \ W ↔ e ∈ U ∧ e ∉ U ∩ W :=
    ⟨fun h => ⟨(mem_sdiff.mp h).1, fun hi => (mem_sdiff.mp h).2 (mem_inter.mp hi).2⟩,
     fun ⟨hu, hi⟩ => mem_sdiff.mpr ⟨hu, fun hw => hi (mem_inter.mpr ⟨hu, hw⟩)⟩⟩
  rw [hmem, hp, hs.edges]
  simp only [mem_insert, mem_singleton, not_or]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hnr, hns⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hnr rfl)
    · exact False.elim (hns rfl)
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, hs.ar, hs.as'⟩
    · exact ⟨Or.inr (Or.inl rfl), hs.br, hs.bs⟩

omit [Fintype V] in
theorem side_join (h : u ≠ v) (hrs : r ≠ s)
    (hp : star g u ∩ star g v = {r,s})
    (h1 : Side (star g u) r s a b i j) (h2 : Side (star g v) r s c d k l) :
    star (merge g h) ⟨u,h⟩ = {a,b,c,d} ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have _ := hrs
  have hu : star g u \ star g v = {a, b} := side_sdiff hp h1
  have hv : star g v \ star g u = {c, d} := side_sdiff (by rwa [inter_comm]) h2
  have hne : ∀ {x y : E}, x ∈ ({a, b} : Finset E) → y ∈ ({c, d} : Finset E) → x ≠ y := by
    intro x y hx hy hxy
    rw [← hu] at hx
    rw [← hv, ← hxy] at hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  refine ⟨?_, hne (by simp) (by simp), hne (by simp) (by simp),
    hne (by simp) (by simp), hne (by simp) (by simp)⟩
  rw [merge_star g h, hu, hv]
  ext e
  simp only [mem_union, mem_insert, mem_singleton, or_assoc]

omit [Fintype V] in
theorem outside_pair (g : E → V × V) {u v : V} (h : u ≠ v)
    (w : Rest v) (hw : w.val ≠ u) (he : r ∈ star g u ∩ star g v) :
    r ∉ star g w.val := by
  simp only [mem_inter, star, mem_filter, mem_univ, true_and] at he ⊢
  have hwv : w.val ≠ v := w.property
  by_cases h1 : (g r).1 = u <;> by_cases h2 : (g r).1 = v <;>
    by_cases h3 : (g r).2 = u <;> by_cases h4 : (g r).2 = v <;>
    simp_all [eq_comm]

#print axioms side_join
#print axioms outside_pair

end RailBridge.Paired

/-!
# Separation rates on one side of a pair

The XOR relation gives the separation rate of each pair in the star.
The marked pair has separation rate `2 / 3`.
Each pair in `U` has separation rate equal to or less than `2 / 3`.
-/

namespace RailBridge.Paired
open Finset

section
variable {E Ω : Type} [Fintype Ω]

private lemma diff_comm (x z : Bool) : diff x z = diff z x := by
  cases x <;> cases z <;> rfl

private lemma sep_symm (p : Ω → ℝ) (y : Ω → E → Bool) (e f : E) :
    sep p y e f = sep p y f e :=
  sum_congr rfl fun w _ => by rw [diff_comm]

private lemma sep_self (p : Ω → ℝ) (y : Ω → E → Bool) (e : E) :
    sep p y e e = 0 := by
  simp [sep, rate, diff]

private lemma diff_eq_of_xor {x₁ x₂ z₁ z₂ : Bool} (h : (x₁ ^^ x₂) = (z₁ ^^ z₂)) :
    diff x₁ x₂ = diff z₁ z₂ := by
  cases x₁ <;> cases x₂ <;> cases z₁ <;> cases z₂ <;> simp_all [diff]

private lemma sep_eq_of_xor (p : Ω → ℝ) (y : Ω → E → Bool) {e₁ e₂ f₁ f₂ : E}
    (h : ∀ w, (y w e₁ ^^ y w e₂) = (y w f₁ ^^ y w f₂)) :
    sep p y e₁ e₂ = sep p y f₁ f₂ :=
  sum_congr rfl fun w _ => by rw [diff_eq_of_xor (h w)]

private lemma xor_swap_diag {x₁ x₂ z₁ z₂ : Bool} (h : (x₁ ^^ x₂) = (z₁ ^^ z₂)) :
    (x₂ ^^ z₂) = (x₁ ^^ z₁) := by
  cases x₁ <;> cases x₂ <;> cases z₁ <;> cases z₂ <;> simp_all

private lemma xor_swap_cross {x₁ x₂ z₁ z₂ : Bool} (h : (x₁ ^^ x₂) = (z₁ ^^ z₂)) :
    (x₁ ^^ z₂) = (x₂ ^^ z₁) := by
  cases x₁ <;> cases x₂ <;> cases z₁ <;> cases z₂ <;> simp_all

end

variable {E Ω : Type} [DecidableEq E] [Fintype Ω] {U : Finset E} {r s a b i j : E}

private lemma sep_eq_of_pair_eq (p : Ω → ℝ) (y : Ω → E → Bool) {e f u v : E}
    (h : ({e, f} : Finset E) = {u, v}) :
    sep p y e f = sep p y u v := by
  have he : e = u ∨ e = v := by
    have : e ∈ ({u, v} : Finset E) := h ▸ mem_insert_self e {f}
    simpa using this
  have hf : f = u ∨ f = v := by
    have : f ∈ ({u, v} : Finset E) := h ▸ mem_insert_of_mem (mem_singleton_self f)
    simpa using this
  have hu : u = e ∨ u = f := by
    have : u ∈ ({e, f} : Finset E) := h.symm ▸ mem_insert_self u {v}
    simpa using this
  have hv : v = e ∨ v = f := by
    have : v ∈ ({e, f} : Finset E) := h.symm ▸ mem_insert_of_mem (mem_singleton_self v)
    simpa using this
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  · rcases hv with rfl | rfl <;> rfl
  · rfl
  · exact sep_symm p y _ _
  · rcases hu with rfl | rfl <;> rfl

theorem side_rates (hs : Side U r s a b i j) (p : Ω → ℝ) (y : Ω → E → Bool)
    (hy : ∀ w, (y w a ^^ y w b) = (y w r ^^ y w s))
    (hab : sep p y a b = 2/3) (har : sep p y a r = 2/3) (hbr : sep p y b r ≤ 2/3) :
    sep p y i j = 2/3 ∧ ∀ e ∈ U, ∀ f ∈ U, sep p y e f ≤ 2/3 := by
  have hrs : sep p y r s = 2/3 := by
    rw [sep_eq_of_xor p y fun w => (hy w).symm, hab]
  have hbs : sep p y b s = 2/3 := by
    rw [sep_eq_of_xor p y fun w => xor_swap_diag (hy w), har]
  have has : sep p y a s ≤ 2/3 := by
    rw [sep_eq_of_xor p y fun w => xor_swap_cross (hy w)]
    exact hbr
  refine ⟨?_, ?_⟩
  · rcases hs.mark with h | h | h | h
    · rw [sep_eq_of_pair_eq p y h, hab]
    · rw [sep_eq_of_pair_eq p y h, hrs]
    · rw [sep_eq_of_pair_eq p y h, har]
    · rw [sep_eq_of_pair_eq p y h, hbs]
  · intro e he f hf
    rw [hs.edges] at he hf
    simp only [mem_insert, mem_singleton] at he hf
    rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl
    all_goals first
      | (rw [sep_self]; norm_num)
      | exact hab.le | (rw [sep_symm]; exact hab.le)
      | exact har.le | (rw [sep_symm]; exact har.le)
      | exact hbr | (rw [sep_symm]; exact hbr)
      | exact hrs.le | (rw [sep_symm]; exact hrs.le)
      | exact hbs.le | (rw [sep_symm]; exact hbs.le)
      | exact has | (rw [sep_symm]; exact has)

#print axioms side_rates

end RailBridge.Paired
