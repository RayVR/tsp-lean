import EvenPairing

/-!
# Binary flows at a vertex pair

For `a` and `b` in `border g {v}`, `reroute g v a b` keeps the flow sum of `tie x a b`.
If `border g {v}` is `{a, b}`, a binary flow gives equal values to `a` and `b`.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

omit [Fintype V] [DecidableEq E] in
private lemma diff_border (he : a ∈ border g {v}) (f : V → ZMod 2) :
    Binary.diff g f a = f v + f (tip g v a) := by
  rcases (tip_edge he).2 with h | h
  · rw [Binary.diff, h, CharTwo.sub_eq_add]
  · rw [Binary.diff, h, CharTwo.sub_eq_add, add_comm]

omit [Fintype V] in
private lemma sum_reroute (ha : a ∈ border g {v}) (hb : b ∈ border g {v})
    (hab : a ≠ b) (x : E → ZMod 2) (f : V → ZMod 2) :
    ∑ e, x e * Binary.diff (reroute g v a b) f e =
      ∑ e, tie x a b e * Binary.diff g f e := by
  have hb' : b ∈ (univ : Finset E).erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
  rw [← add_sum_erase univ _ (mem_univ a), ← add_sum_erase (univ.erase a) _ hb',
    ← add_sum_erase univ _ (mem_univ a), ← add_sum_erase (univ.erase a) _ hb']
  have hrest :
      ∑ e ∈ (univ.erase a).erase b, x e * Binary.diff (reroute g v a b) f e =
        ∑ e ∈ (univ.erase a).erase b, tie x a b e * Binary.diff g f e := by
    refine sum_congr rfl fun e he => ?_
    have heb : e ≠ b := (mem_erase.mp he).1
    have hea : e ≠ a := (mem_erase.mp (mem_erase.mp he).2).1
    simp [Binary.diff, reroute, tie, hea, heb]
  rw [hrest, ← add_assoc, ← add_assoc]
  congr 1
  rw [diff_border ha f, diff_border hb f]
  simp only [reroute, tie, ↓reduceIte, hab.symm, Function.update_self,
    Function.update_of_ne hab, Binary.diff, sub_self, mul_zero, add_zero]
  rw [CharTwo.sub_eq_add, ← mul_add]
  congr 1
  symm
  rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]

omit [Fintype V] in
theorem reroute_flow (ha : a ∈ border g {v}) (hb : b ∈ border g {v}) (hab : a ≠ b) (x : E → ZMod 2) :
    Binary.Flow (reroute g v a b) x ↔ Binary.Flow g (tie x a b) := by
  simp only [Binary.Flow, sum_reroute ha hb hab x]

omit [Fintype V] in
theorem two_equal (hs : border g {v} = {a,b}) (hab : a ≠ b)
    (hx : Binary.Flow g x) : x a = x b := by
  let f : V → ZMod 2 := fun u => if u = v then 1 else 0
  have ha : a ∈ border g {v} := by rw [hs]; simp
  have hb : b ∈ border g {v} := by rw [hs]; simp
  have hzero : ∀ e ∈ (univ : Finset E), e ∉ border g {v} →
      x e * Binary.diff g f e = 0 := by
    intro e _ he
    simp only [mem_border, mem_singleton, not_not] at he
    simp [Binary.diff, f, he]
  have hsum := hx f
  rw [← sum_subset (subset_univ (border g {v})) hzero, hs, sum_pair hab,
    diff_border ha f, diff_border hb f] at hsum
  simp only [f, if_pos rfl, if_neg (tip_edge ha).1, if_neg (tip_edge hb).1,
    add_zero, mul_one] at hsum
  exact sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; exact hsum)

end
end RailBridge.Uniform

/-!
# Conditional means

A flow after the change gives a flow with two equal values on the initial graph.
Its value on the new loop is free. Each flow with equal values has two preimages.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

omit [Fintype V] [DecidableEq V] in
private theorem tied_sum {h : E → V × V} (hab : a ≠ b)
    (hh : ∀ x, Binary.Flow h x ↔ Binary.Flow g (tie x a b))
    (F : Finset E → ℝ) :
    (∑ x ∈ allCycles h, F (selected (tie x a b))) =
    2 * ∑ z ∈ aligned g a b, F (selected z) := by
  have back (z : E → ZMod 2) (hz : z a = z b) (i : ZMod 2) :
      tie (Function.update z b i) a b = z := by
    simp [tie, Function.update_of_ne hab, hz, Function.update_idem]
  calc
    _ = ∑ p ∈ (aligned g a b) ×ˢ (univ : Finset (ZMod 2)), F (selected p.1) := by
      apply sum_bij (fun x _ => (tie x a b, x b))
      · intro x hx
        exact mem_product.mpr ⟨mem_filter.mpr
          ⟨mem_cycle.mpr ((hh x).mp (mem_cycle.mp hx)), by simp [tie, hab]⟩, mem_univ _⟩
      · intro x _ y _ he
        obtain ⟨he,hb⟩ := Prod.mk.inj he
        funext c
        by_cases hc : c = b
        · exact hc.symm ▸ hb
        · simpa [tie, hc] using congrFun he c
      · rintro ⟨z,i⟩ hp
        obtain ⟨hz,he⟩ := mem_filter.mp (mem_product.mp hp).1
        refine ⟨Function.update z b i, mem_cycle.mpr ((hh _).mpr ?_), ?_⟩
        · rw [back z he]
          exact mem_cycle.mp hz
        · simp [back z he]
      · intros
        rfl
    _ = _ := by rw [sum_product]; simp [ZMod.card, mul_sum]

omit [Fintype V] [DecidableEq V] in
theorem tied_average {h : E → V × V} (hab : a ≠ b)
    (hh : ∀ x, Binary.Flow h x ↔ Binary.Flow g (tie x a b))
    (F : Finset E → ℝ) :
    (∑ x ∈ allCycles h, F (selected (tie x a b))) / ((allCycles h).card : ℝ) =
      (∑ z ∈ aligned g a b, F (selected z)) / ((aligned g a b).card : ℝ) := by
  have hc : ((allCycles h).card : ℝ) = 2 * ((aligned g a b).card : ℝ) := by
    simpa using tied_sum hab hh (fun _ => 1)
  rw [tied_sum hab hh, hc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem score_sum (g : E → V × V) (v : V) (D : Finset E)
    (T : Finset (E → ZMod 2)) :
    (∑ x ∈ T, score g v D (selected x)) / (T.card : ℝ) =
      ∑ U : Finset V, (by
        classical
        exact (((T.filter fun x => clean g v D (selected x) U).card : ℝ) / T.card)) := by
  classical
  simp only [score, ← sum_boole]
  rw [sum_comm, sum_div]

omit [Fintype V] [DecidableEq V] in
theorem average_one (g : E → V × V) : average g (fun _ => 1) = 1 := by
  have h := card_allCycles_pos g
  simp [average, ne_of_gt h]

omit [Fintype V] [DecidableEq V] in
theorem average_mono {F H : Finset E → ℝ} (hle : ∀ X, F X ≤ H X) :
    average g F ≤ average g H :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => hle _) (by positivity)

end
end RailBridge.Uniform

/-!
# Symmetry of aligned flows

A translation by an unaligned binary flow gives a bijection between the aligned flows and the unaligned flows.
Thus the number of all binary flows is equal to the number of aligned flows, or it is 2 times that number.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

private lemma zmod2_add_eq_iff {u₁ u₂ v₁ v₂ : ZMod 2} (hv : v₁ ≠ v₂) :
    u₁ + v₁ = u₂ + v₂ ↔ u₁ ≠ u₂ := by
  fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v₁ <;> fin_cases v₂ <;>
    simp_all [CharTwo.add_self_eq_zero]

omit [Fintype V] [DecidableEq V] in
private lemma add_mem_cycles (hx : x ∈ allCycles g) (hy : y ∈ allCycles g) :
    x + y ∈ allCycles g :=
  mem_cycle.mpr (Binary.Flow.add (mem_cycle.mp hx) (mem_cycle.mp hy))

omit [Fintype V] [DecidableEq V] in
theorem aligned_cases (g : E → V × V) (a b : E) :
    aligned g a b = allCycles g ∨
      (allCycles g).card = 2 * (aligned g a b).card := by
  by_cases h : ∃ y ∈ allCycles g, y a ≠ y b
  · rcases h with ⟨y, hy, hyne⟩
    right
    have hcard :
        ((allCycles g).filter fun x => ¬ x a = x b).card = (aligned g a b).card := by
      refine card_bij (fun x _ => x + y) ?_ ?_ ?_
      · intro x hx
        rcases mem_filter.mp hx with ⟨hxc, hxne⟩
        exact mem_filter.mpr ⟨add_mem_cycles hxc hy, (zmod2_add_eq_iff hyne).mpr hxne⟩
      · intro x₁ _ x₂ _ hEq
        exact add_right_cancel hEq
      · intro z hz
        rcases mem_filter.mp hz with ⟨hzc, hzeq⟩
        refine ⟨z + y, mem_filter.mpr ⟨add_mem_cycles hzc hy, ?_⟩, ?_⟩
        · exact (zmod2_add_eq_iff hyne).not.mpr (not_not.mpr hzeq)
        · ext e
          simp [add_assoc, CharTwo.add_self_eq_zero]
    have hsplit := filter_card_add_filter_neg_card_eq_card
      (s := allCycles g) (p := fun x => x a = x b)
    change (aligned g a b).card + ((allCycles g).filter fun x => ¬ x a = x b).card =
      (allCycles g).card at hsplit
    omega
  · left
    push_neg at h
    exact filter_eq_self.mpr h

omit [Fintype V] [DecidableEq V] in
theorem aligned_pos (g : E → V × V) (a b : E) :
    0 < (aligned g a b).card :=
  card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_cycle.mpr (by simp [Binary.Flow]), rfl⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem aligned_gain {P : (E → ZMod 2) → Prop}
    (h : ∀ x ∈ allCycles g, x a ≠ x b → P x →
      ∃ y ∈ allCycles g, y a ≠ y b ∧ ∀ z, P z → P (z + y))
    [DecidablePred P] :
    (((allCycles g).filter P).card : ℝ) / (allCycles g).card ≤
      (((aligned g a b).filter P).card : ℝ) / (aligned g a b).card := by
  rcases aligned_cases g a b with hEq | hHalf
  · rw [hEq]
  · have hU :
        (((allCycles g).filter P).filter fun x => ¬ x a = x b).card ≤
          ((aligned g a b).filter P).card := by
      set U := ((allCycles g).filter P).filter fun x => ¬ x a = x b
      rcases U.eq_empty_or_nonempty with hEmpty | ⟨x₀, hx₀⟩
      · simp [hEmpty]
      · rcases mem_filter.mp hx₀ with ⟨hx₀P, hx₀ne⟩
        rcases mem_filter.mp hx₀P with ⟨hx₀c, hPx₀⟩
        rcases h x₀ hx₀c hx₀ne hPx₀ with ⟨y, hyc, hyne, hyP⟩
        refine card_le_card_of_injOn (· + y) ?_ (add_left_injective y).injOn
        intro x hx
        rcases mem_filter.mp (mem_coe.mp hx) with ⟨hxP, hxne⟩
        rcases mem_filter.mp hxP with ⟨hxc, hPx⟩
        exact mem_coe.mpr <| mem_filter.mpr
          ⟨mem_filter.mpr ⟨add_mem_cycles hxc hyc, (zmod2_add_eq_iff hyne).mpr hxne⟩,
            hyP x hPx⟩
    have hsplit := filter_card_add_filter_neg_card_eq_card
      (s := (allCycles g).filter P) (p := fun x => x a = x b)
    have hcomm : ((allCycles g).filter P).filter (fun x => x a = x b) =
        (aligned g a b).filter P := filter_comm ..
    rw [hcomm] at hsplit
    have hle : ((allCycles g).filter P).card ≤ 2 * ((aligned g a b).filter P).card := by
      omega
    have hc : (0 : ℝ) < (allCycles g).card := Nat.cast_pos.mpr (card_allCycles_pos g)
    have ha : (0 : ℝ) < (aligned g a b).card := Nat.cast_pos.mpr (aligned_pos g a b)
    rw [div_le_div_iff₀ hc ha, hHalf]
    have hnat :
        ((allCycles g).filter P).card * (aligned g a b).card ≤
          ((aligned g a b).filter P).card * (2 * (aligned g a b).card) := by
      calc
        ((allCycles g).filter P).card * (aligned g a b).card
          ≤ 2 * ((aligned g a b).filter P).card * (aligned g a b).card :=
            Nat.mul_le_mul_right _ hle
        _ = ((aligned g a b).filter P).card * (2 * (aligned g a b).card) := by ring
    exact_mod_cast hnat

end
end RailBridge.Uniform

/-!
# Clean component translation

Set all values of a flow on a clean component to zero.
The result is a flow and agrees with the initial flow at the two edges.
Addition of this flow preserves the clean component.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}
variable {v r : V} {a b : E} {k : V → ℕ} {x y : E → ZMod 2}

private lemma clean_add_outside (hy : ∀ e : E, (g e).1 ∈ U ∨ (g e).2 ∈ U → y e = 0)
    {z : E → ZMod 2} (hz : clean g v D (selected z) U) :
    clean g v D (selected (z + y)) U := by
  obtain ⟨hUz, hvz, hDz⟩ := hz
  obtain ⟨hUne, hUsub, hUJz, hUdisjz⟩ := mem_clusters.mp hUz
  have hsel : ∀ e : E, (g e).1 ∈ U ∨ (g e).2 ∈ U →
      (e ∈ selected (z + y) ↔ e ∈ selected z) := by
    intro e he
    simp [selected, Pi.add_apply, hy e he]
  refine ⟨mem_clusters.mpr ⟨hUne, hUsub, ?_, ?_⟩, hvz, ?_⟩
  · intro u hu w hw f hf
    refine hUJz u hu w hw f fun e he => hf e ?_
    obtain ⟨hez, hein⟩ := mem_inter.mp he
    exact mem_inter.mpr ⟨(hsel e (Or.inl (mem_inside.mp hein).1)).mpr hez, hein⟩
  · rw [disjoint_left]
    intro e hezy heac
    obtain ⟨_, _, hneU⟩ := mem_across.mp heac
    have htouch : (g e).1 ∈ U ∨ (g e).2 ∈ U := by
      by_contra h
      push_neg at h
      exact hneU ⟨fun h1 => (h.1 h1).elim, fun h2 => (h.2 h2).elim⟩
    exact disjoint_left.mp hUdisjz ((hsel e htouch).mp hezy) heac
  · intro e he h1
    obtain ⟨heD, hezy⟩ := mem_inter.mp he
    exact hDz e (mem_inter.mpr ⟨heD, (hsel e (Or.inl h1)).mp hezy⟩) h1

theorem clean_translate (ha : a ∈ border g {v}) (hb : b ∈ border g {v})
    (hx : x ∈ allCycles g) (hne : x a ≠ x b) (hc : clean g v D (selected x) U) :
    ∃ y ∈ allCycles g, y a ≠ y b ∧ ∀ z : E → ZMod 2,
      clean g v D (selected z) U → clean g v D (selected (z + y)) U := by
  obtain ⟨hUx, hvU, _⟩ := hc
  have hdisj : Disjoint (selected x) (across g univ U) := (mem_clusters.mp hUx).2.2.2
  have hcross : ∀ e : E, x e ≠ 0 → ((g e).1 ∈ U ↔ (g e).2 ∈ U) := by
    intro e he
    by_contra hneU
    exact disjoint_left.mp hdisj (mem_filter.mpr ⟨mem_univ e, he⟩)
      (mem_across.mpr ⟨mem_univ _, mem_univ _, hneU⟩)
  let y : E → ZMod 2 := fun e => if (g e).1 ∉ U ∧ (g e).2 ∉ U then x e else 0
  have hy_cyc : y ∈ allCycles g := by
    rw [mem_cycle]
    intro f
    let f' : V → ZMod 2 := fun i => if i ∈ U then 0 else f i
    have hsum : ∑ e : E, x e * Binary.diff g f' e = 0 := (mem_cycle.mp hx) f'
    rw [← hsum]
    refine sum_congr rfl fun e _ => ?_
    by_cases h1 : (g e).1 ∈ U <;> by_cases h2 : (g e).2 ∈ U
    · simp [y, f', Binary.diff, h1, h2]
    · have hx0 : x e = 0 := by_contra fun he => h2 ((hcross e he).mp h1)
      simp [y, h1, h2, hx0]
    · have hx0 : x e = 0 := by_contra fun he => h1 ((hcross e he).mpr h2)
      simp [y, h1, h2, hx0]
    · simp [y, f', Binary.diff, h1, h2]
  have hy_eq : ∀ e ∈ border g {v}, y e = x e := by
    intro e he
    have hout : (g e).1 ∉ U ∨ (g e).2 ∉ U := by
      rcases (tip_edge he).2 with h | h <;> rw [h]
      · exact Or.inl hvU
      · exact Or.inr hvU
    by_cases hx0 : x e = 0
    · simp [y, hx0]
    · have hiff := hcross e hx0
      rcases hout with h1 | h2
      · have h2 : (g e).2 ∉ U := fun h => h1 (hiff.mpr h)
        simp [y, h1, h2]
      · have h1 : (g e).1 ∉ U := fun h => h2 (hiff.mp h)
        simp [y, h1, h2]
  have hy_ne : y a ≠ y b := by
    rw [hy_eq a ha, hy_eq b hb]
    exact hne
  have hy_zero : ∀ e : E, (g e).1 ∈ U ∨ (g e).2 ∈ U → y e = 0 := by
    intro e he
    have hnot : ¬ ((g e).1 ∉ U ∧ (g e).2 ∉ U) := by tauto
    simp [y, hnot]
  exact ⟨y, hy_cyc, hy_ne, fun z hz => clean_add_outside hy_zero hz⟩

end
end RailBridge.Uniform
