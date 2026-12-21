import FourComplements

/-!
# Arm borders and vertex classes

A connected edge set is the union of `X` and arm edges `a i` from a root `o`.
Each set `U i` is nonempty and does not contain `o`.
No edge of `X` and no other arm `a j` crosses the border of `U i`.
Then each arm `a i` crosses the border of `U i`.
Also, each vertex not equal to `o` is in only one set `U i`.
-/

namespace RailBridge.Uniform
open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}
variable {J : Type} [Fintype J] [DecidableEq J] [Nontrivial J]

omit [Nontrivial J] in
/-- Show that each arm `a i` crosses `border g (U i)` and that each vertex `v ≠ o` is in only one `U i`. -/
theorem arm_classes (X : Finset E) (o : V) (a : J → E) (U : J → Finset V)
    (hx : X ∩ border g {o} = ∅) (ha : ∀ i, a i ∈ border g {o})
    (hc : Connected g (X ∪ univ.image a))
    (hn : ∀ i, (U i).Nonempty) (ho : ∀ i, o ∉ U i)
    (hm : ∀ i, X ∩ border g (U i) = ∅)
    (hs : ∀ i j, i ≠ j → a j ∉ border g (U i)) :
    (∀ i, a i ∈ border g (U i)) ∧ (∀ v, v ≠ o → ∃! i, v ∈ U i) := by
  have hcross : ∀ i, a i ∈ border g (U i) := by
    intro i
    have hne : U i ≠ univ := fun h => ho i (h ▸ mem_univ o)
    have hpos := connected_border_pos hc (U i) (hn i) hne
    obtain ⟨e, he⟩ := card_pos.mp hpos
    rcases mem_inter.mp he with ⟨heU, heB⟩
    rcases mem_union.mp heU with heX | heA
    · exfalso
      have : e ∈ X ∩ border g (U i) := mem_inter.mpr ⟨heX, heB⟩
      simp [hm i] at this
    · rcases mem_image.mp heA with ⟨j, -, rfl⟩
      by_cases hij : i = j
      · subst hij
        exact heB
      · exact absurd heB (hs i j hij)
  have harm_end (k : J) {u w : V} (hu : u = o)
      (hiff : ∀ i, a k ∈ border g (U i) ↔ ¬ (u ∈ U i ↔ w ∈ U i)) :
      ∃! i, w ∈ U i := by
    refine ⟨k, ?_, ?_⟩
    · have h := (hiff k).mp (hcross k)
      simpa [hu, ho k] using h
    · intro i hi
      by_contra hik
      have h : ¬ (u ∈ U i ↔ w ∈ U i) := by simp [hu, ho i, hi]
      exact hs i k hik ((hiff i).mpr h)
  let f : V → Bool := fun v => decide (v = o ∨ ∃ i, v ∈ U i ∧ ∀ j, v ∈ U j → j = i)
  have hf : ∀ e ∈ X ∪ univ.image a, f (g e).1 = f (g e).2 := by
    intro e he
    rcases mem_union.mp he with heX | heA
    · have hxo : e ∉ border g {o} := fun hb => by
        have : e ∈ X ∩ border g {o} := mem_inter.mpr ⟨heX, hb⟩
        simp [hx] at this
      have hoiff : (g e).1 = o ↔ (g e).2 = o := by
        simpa [mem_border] using hxo
      have huiff (i : J) : (g e).1 ∈ U i ↔ (g e).2 ∈ U i := by
        have hxi : e ∉ border g (U i) := fun hb => by
          have : e ∈ X ∩ border g (U i) := mem_inter.mpr ⟨heX, hb⟩
          simp [hm i] at this
        simpa [mem_border] using hxi
      simp only [f, decide_eq_decide]
      constructor <;> rintro (h | ⟨i, hi, huniq⟩)
      · exact Or.inl (hoiff.mp h)
      · exact Or.inr ⟨i, (huiff i).mp hi, fun j hj => huniq j ((huiff j).mpr hj)⟩
      · exact Or.inl (hoiff.mpr h)
      · exact Or.inr ⟨i, (huiff i).mpr hi, fun j hj => huniq j ((huiff j).mp hj)⟩
    · rcases mem_image.mp heA with ⟨k, -, rfl⟩
      have hko : ¬ ((g (a k)).1 = o ↔ (g (a k)).2 = o) := by
        simpa [mem_border] using ha k
      by_cases h1 : (g (a k)).1 = o
      · have h2 : ∃! i, (g (a k)).2 ∈ U i :=
          harm_end k h1 (fun _ => mem_border)
        simp only [f, decide_eq_decide]
        exact iff_of_true (Or.inl h1) (Or.inr h2)
      · have h2 : (g (a k)).2 = o := by tauto
        have h1' : ∃! i, (g (a k)).1 ∈ U i :=
          harm_end k h2 (fun _ => by rw [mem_border]; exact not_congr iff_comm)
        simp only [f, decide_eq_decide]
        exact iff_of_true (Or.inr h1') (Or.inl h2)
  refine ⟨hcross, fun v hv => ?_⟩
  have hfv : f v = f o := hc f hf v o
  have htrue : f v = true := by simpa [f] using hfv
  rcases of_decide_eq_true htrue with rfl | hu
  · exact absurd rfl hv
  · exact hu

#print axioms arm_classes

end RailBridge.Uniform

/-!
## Cut edges of a leg

Only the arm `a i` of `L i` can cross the cut of `U i`.
A loop at `o` cannot cross a cut.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}
variable {J : Type} [Fintype J] [DecidableEq J] [Nontrivial J]

omit [Fintype V] [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J] [Nontrivial J] in
private lemma mem_unique_of_other {o v₁ v₂ : V} {U : J → Finset V} {i : J}
    (hv₁ : v₁ ≠ o) (hv₂ : v₂ ≠ o)
    (hu : ∀ v, v ≠ o → ∃! j, v ∈ U j)
    (hagree : ∀ j, j ≠ i → (v₁ ∈ U j ↔ v₂ ∈ U j))
    (h1 : v₁ ∈ U i) : v₂ ∈ U i := by
  if h2 : v₂ ∈ U i then
    exact h2
  else
    exfalso
    obtain ⟨k, hk, _⟩ := hu v₂ hv₂
    have hki : k ≠ i := fun h => h2 (h ▸ hk)
    exact hki ((hu v₁ hv₁).unique ((hagree k hki).mpr hk) h1)

omit [Fintype V] [Fintype J] [DecidableEq J] [Nontrivial J] in
/-- Only the arm `a i` of `L i` can cross the cut of `U i`. -/
theorem arm_leg_use (o : V) (a : J → E) (U : J → Finset V) (L Y : J → Finset E)
    (hu : ∀ v, v ≠ o → ∃! i, v ∈ U i)
    (hroot : ∀ i, L i ∩ border g {o} = {a i})
    (hc : ∀ i, Y i ∩ border g (U i) = ∅)
    (i : J) (huse : ∀ e, e ∈ L i → e ≠ a i → (e ∈ Y i ∨ ∀ j, j ≠ i → e ∈ Y j)) :
    ∀ e, e ∈ L i → e ≠ a i → e ∉ border g (U i) := by
  intro e heL hne
  have hnotB : ∀ j, e ∈ Y j → e ∉ border g (U j) := fun j hY hB => by
    have hmem : e ∈ Y j ∩ border g (U j) := mem_inter.mpr ⟨hY, hB⟩
    rw [hc j] at hmem
    exact not_mem_empty e hmem
  rcases huse e heL hne with hYi | hother
  · exact hnotB i hYi
  · have hnoo : e ∉ border g {o} := fun hBo => by
      have hmem : e ∈ L i ∩ border g {o} := mem_inter.mpr ⟨heL, hBo⟩
      rw [hroot i, mem_singleton] at hmem
      exact hne hmem
    have hoo : (g e).1 = o ↔ (g e).2 = o :=
      Decidable.of_not_not fun h => hnoo <| mem_border.mpr fun hiff => by
        rw [mem_singleton, mem_singleton] at hiff
        exact h hiff
    intro hB
    apply mem_border.mp hB
    if h1 : (g e).1 = o then
      have h2 : (g e).2 = o := hoo.mp h1
      rw [h1, h2]
    else
      have h2 : (g e).2 ≠ o := fun h => h1 (hoo.mpr h)
      have hagree : ∀ j, j ≠ i → ((g e).1 ∈ U j ↔ (g e).2 ∈ U j) := fun j hji =>
        Decidable.of_not_not fun h => hnotB j (hother j hji) (mem_border.mpr h)
      exact ⟨mem_unique_of_other h1 h2 hu hagree,
        mem_unique_of_other h2 h1 hu (fun j hji => (hagree j hji).symm)⟩

#print axioms arm_leg_use

end RailBridge.Uniform

/-!
## Endpoint parity of an arm

An edge set has one edge in a cut.
If one boundary vertex is not in the vertex set, then the other boundary vertex is in the vertex set.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] [DecidableEq E] in
/-- If an edge set `F` has one edge `a` in `border g U`, parity boundary `{o, m}`, and `o ∉ U`, then `m ∈ U`. -/
theorem arm_parity_end (o m : V) (U : Finset V) (F : Finset E) (a : E)
    (ho : o ∉ U) (ha : a ∈ F) (hc : a ∈ border g U)
    (hz : ∀ e ∈ F, e ≠ a → e ∉ border g U)
    (hp : ∀ f : V → ZMod 2,
      (∑ e ∈ F, (f (g e).1 + f (g e).2)) = f o + f m) :
    m ∈ U := by
  let f : V → ZMod 2 := fun v => if v ∈ U then 1 else 0
  have hsum := hp f
  rw [sum_eq_single_of_mem a ha] at hsum
  · by_contra hm
    have h1 : f (g a).1 + f (g a).2 = 1 := by
      rw [mem_border] at hc
      by_cases h1 : (g a).1 ∈ U <;> by_cases h2 : (g a).2 ∈ U <;> simp [f, h1, h2] at hc ⊢
    simp [f, ho, hm, h1] at hsum
  · intro e he hne
    have hnb := hz e he hne
    rw [mem_border, not_not] at hnb
    simp only [f, hnb, CharTwo.add_self_eq_zero]

#print axioms arm_parity_end

end RailBridge.Uniform

/-!
## A local choice of the missing edge

Two or more legs have a common pair of ends.
Each choice can omit one edge at the first end.
Only two legs need the edge conditions for the other end.
If no choice gives a connection, the cuts put the common second end in different classes.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}
variable {J : Type} [Fintype J] [DecidableEq J]

/-- The second end cannot be in two distinct classes. -/
theorem arm_choice (X : Finset E) (o m : V) (a : J → E) (L Y : J → Finset E)
    (hx : X ∩ border g {o} = ∅)
    (hc : Connected g (X ∪ univ.image a))
    (hl : ∀ i, L i ∩ border g {o} = {a i})
    (hp : ∀ i, ∀ f : V → ZMod 2,
      (∑ e ∈ L i, (f (g e).1 + f (g e).2)) = f o + f m)
    (ha : ∀ i j, i ≠ j → a j ∈ Y i)
    (hu : ∃ i j : J, i ≠ j ∧ ∀ k : J, k = i ∨ k = j →
      ∀ e ∈ L k, e ≠ a k → e ∈ Y k ∨ ∀ l, l ≠ k → e ∈ Y l) :
    ∃ i, Connected g (X ∪ Y i) := by
  classical
  have hs (i) : a i ∈ L i ∧ a i ∈ border g {o} := by
    apply mem_inter.mp
    rw [hl]
    simp
  by_contra h
  have hb (i) : ∃ U : Finset V, U.Nonempty ∧ o ∉ U ∧
      X ∩ border g U = ∅ ∧ Y i ∩ border g U = ∅ := by
    have hd : ¬ Connected g (X ∪ Y i) := fun hi => h ⟨i, hi⟩
    unfold Connected at hd
    push_neg at hd
    obtain ⟨f, hf, u, v, hne⟩ := hd
    let U := univ.filter fun v => f v ≠ f o
    have hn : U.Nonempty := by
      by_cases hu : f u = f o
      · exact ⟨v, by simp [U, ← hu, Ne.symm hne]⟩
      · exact ⟨u, by simp [U, hu]⟩
    have hm (S : Finset E) (hsub : S ⊆ X ∪ Y i) : S ∩ border g U = ∅ := by
      ext e
      by_cases he : e ∈ S
      · simp [he, mem_border, U, hf e (hsub he)]
      · simp [he]
    exact ⟨U, hn, by simp [U], hm X subset_union_left, hm (Y i) subset_union_right⟩
  choose U hn ho hX hY using hb
  obtain ⟨hm, hclass⟩ := arm_classes X o a U hx (fun i => (hs i).2) hc hn ho hX
    (fun i j hne hcross => by
      have ht : a j ∈ Y i ∩ border g (U i) := mem_inter.mpr ⟨ha i j hne, hcross⟩
      simp [hY] at ht)
  obtain ⟨i, j, hij, huse⟩ := hu
  have hall (k) (hk : k = i ∨ k = j) : m ∈ U k :=
    arm_parity_end o m (U k) (L k) (a k) (ho k) (hs k).1 (hm k)
      (arm_leg_use o a U L Y hclass hl hY k (huse k hk)) (hp k)
  have hmi := hall i (.inl rfl)
  have hmo : m ≠ o := fun h => ho i (h ▸ hmi)
  exact hij ((hclass m hmo).unique hmi (hall j (.inr rfl)))

#print axioms arm_choice

end RailBridge.Uniform
