import PairFold
import StarHalf

/-!
# Tours from marked quartic graphs

Each color class of a parity state is an even subgraph.
A marked quartic graph gives a tour mixture for `graphPoint 4 g`.
-/

namespace RailBridge.Paired
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u v : V} {r s : E}

omit [Fintype E] [DecidableEq E] in
private lemma edge_sum_star {f : V → ZMod 2} (e : E) :
    f (g e).1 + f (g e).2 =
      ∑ v : V, if decide ((g e).1 = v) ≠ decide ((g e).2 = v) then f v else 0 := by
  by_cases h : (g e).1 = (g e).2
  · have hz : ∀ z : ZMod 2, z + z = 0 := by decide
    rw [h, hz]
    symm
    refine sum_eq_zero fun v _ => ?_
    simp [h]
  · have hmem : ∀ v : V,
        (decide ((g e).1 = v) ≠ decide ((g e).2 = v)) ↔ v = (g e).1 ∨ v = (g e).2 := by
      intro v
      rcases eq_or_ne v (g e).1 with h1 | h1 <;> rcases eq_or_ne v (g e).2 with h2 | h2
      · exact (h (h1.symm.trans h2)).elim
      · simp [h1, Ne.symm h]
      · simp [h2, h]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    simp_rw [hmem]
    rw [← sum_filter]
    have hfilt : univ.filter (fun v : V => v = (g e).1 ∨ v = (g e).2) = {(g e).1, (g e).2} := by
      ext v
      simp
    rw [hfilt, sum_pair h]

omit [Fintype V] [DecidableEq E] in
private lemma star_color_zero {x : E → Bool} (hx : Parity g x) (hq : Quartic g)
    (b : Bool) (v : V) :
    (∑ e ∈ star g v, if x e = b then (1 : ZMod 2) else 0) = 0 := by
  have heven : ((∑ e ∈ star g v, (x e).toNat : ℕ) : ZMod 2) = 0 := by
    obtain ⟨k, hk⟩ := hx v
    rw [hk, Nat.cast_add]
    have hz : ∀ z : ZMod 2, z + z = 0 := by decide
    exact hz k
  cases b
  · have hterm : ∀ e : E,
        (if x e = false then (1 : ZMod 2) else 0) = 1 + ((x e).toNat : ZMod 2) := by
      intro e
      cases x e <;> decide
    simp_rw [hterm, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, hq.degree v,
      ← Nat.cast_sum, heven, add_zero]
    decide
  · have hterm : ∀ e : E,
        (if x e = true then (1 : ZMod 2) else 0) = ((x e).toNat : ZMod 2) := by
      intro e
      cases x e <;> decide
    simp_rw [hterm, ← Nat.cast_sum]
    exact heven

omit [DecidableEq E] in
theorem even_color {x : E → Bool} (hx : Parity g x) (hq : Quartic g) (b : Bool) :
    EvenState g (color x b) := by
  intro f
  simp_rw [edge_sum_star]
  rw [sum_comm]
  refine sum_eq_zero fun v _ => ?_
  have hswap : (∑ e ∈ color x b,
        if decide ((g e).1 = v) ≠ decide ((g e).2 = v) then f v else 0) =
      (∑ e ∈ star g v, if x e = b then (1 : ZMod 2) else 0) * f v := by
    rw [color, sum_filter, sum_mul, star, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h1 : x e = b <;>
      by_cases h2 : decide ((g e).1 = v) ≠ decide ((g e).2 = v) <;>
      simp [h1, h2]
  rw [hswap, star_color_zero hx hq b v, zero_mul]

/-- The rank test for two even colors gives one tour distribution for all metrics. -/
theorem ColorRank.tours [Nontrivial V] {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {x : Ω → E → Bool}
    (hr : ColorRank g p x) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (he : ∀ i b, EvenState g (color (x i) b)) (o : V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, TSPRealTours.IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * TSPRealTours.pathCost c o (l i) o) ≤ (4 / 3 - 1 / (3 * (Fintype.card V : ℝ))) *
        FractionalCuts.objective c (graphPoint 4 g) := by
  let S (a : Ω × Bool) := color (x a.1) a.2
  have hu : ∀ i e, ∃! b : Bool, e ∈ S (i,b) := fun i e =>
    ⟨x i e, by simp [S, color], fun b hb => by simpa [S, color, eq_comm] using hb⟩
  have hs : ∀ a, EvenState g (S a) := fun a => he a.1 a.2
  have hcut : ∀ z, PathSubtour.Nonconstant z → 2 * Fintype.card Bool ≤ boundary g z := by
    simpa using four_cut_of_rank hp1 hu hs hr
  simpa using rank_graph_tours o hcut p S hp hp1 hu hs (by
    rw [show (Fintype.card Bool : ℝ) / 6 = 1 / 3 by norm_num]
    exact hr)

#print axioms ColorRank.tours

theorem marked_tours [Nontrivial V] (hq : Quartic g) (hm : Marked g) (o : V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, TSPRealTours.IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * TSPRealTours.pathCost c o (l i) o) ≤ (4 / 3 - 1 / (3 * (Fintype.card V : ℝ))) *
        FractionalCuts.objective c (graphPoint 4 g) := by
  classical
  have hpair : ∀ v, ∃ a b, a ∈ star g v ∧ b ∈ star g v ∧ a ≠ b := fun v => by
    have hgt : 1 < (star g v).card := by rw [hq.degree v]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    exact ⟨a, b, ha, hb, hab⟩
  choose A B hAB using hpair
  obtain ⟨Ω, hΩ, p, x, hp, hp1, hpar, hr, _, _⟩ := hm A B hAB
  exact hr.tours hp hp1 (fun i => even_color (hpar i) hq) o

#print axioms even_color
#print axioms marked_tours

end RailBridge.Paired

/-!
# `Marked` quartic graphs on 2 vertices

A quartic graph on 2 vertices has the same star at each vertex.
This star contains 4 nonloop edges.
The 3 equal partitions of these 4 edges give a `Marked` distribution with 0 `loss`.
-/

namespace RailBridge.Paired
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u v : V} {r s : E}

omit [Fintype V] [DecidableEq E] in
lemma star_mem_two {a b : V} (hab : a ≠ b) (hV : ∀ w : V, w = a ∨ w = b)
    (v : V) (e : E) :
    e ∈ star g v ↔ (g e).1 ≠ (g e).2 := by
  simp only [star, mem_filter, mem_univ, true_and]
  rcases hV v with rfl | rfl <;>
    rcases hV (g e).1 with h1 | h1 <;>
    rcases hV (g e).2 with h2 | h2 <;>
    simp [h1, h2, hab, hab.symm]

private def pairColor (e0 e1 e2 e3 : E) : Fin 3 → E → Bool
  | ⟨0, _⟩, e => decide (e = e0 ∨ e = e1)
  | ⟨1, _⟩, e => decide (e = e0 ∨ e = e2)
  | ⟨2, _⟩, e => decide (e = e0 ∨ e = e3)

omit [Fintype E] in
private lemma pairColor_sum {e0 e1 e2 e3 : E}
    (h01 : e0 ≠ e1) (h02 : e0 ≠ e2) (h03 : e0 ≠ e3)
    (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3) (i : Fin 3) :
    (∑ e ∈ ({e0, e1, e2, e3} : Finset E), (pairColor e0 e1 e2 e3 i e).toNat) = 2 := by
  fin_cases i <;>
    simp [pairColor, sum_insert, h01, h02, h03, h12, h13, h23,
      h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]

private lemma card_eq_four {α : Type} [DecidableEq α] {t : Finset α} (ht : t.card = 4) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ t = {a, b, c, d} := by
  obtain ⟨a, t', hat', rfl, ht'⟩ := card_eq_succ.mp ht
  obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := card_eq_three.mp ht'
  simp only [mem_insert, mem_singleton, not_or] at hat'
  exact ⟨a, b, c, d, hat'.1, hat'.2.1, hat'.2.2, hbc, hbd, hcd, rfl⟩

omit [Fintype E] in
private lemma pairColor_hit {e0 e1 e2 e3 : E}
    (h01 : e0 ≠ e1) (h02 : e0 ≠ e2) (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (i : Fin 3) (b : Bool) :
    ∃ d ∈ ({e0, e1, e2, e3} : Finset E), pairColor e0 e1 e2 e3 i d = b := by
  fin_cases i <;> cases b
  · exact ⟨e2, by simp, by simp [pairColor, h02.symm, h12.symm]⟩
  · exact ⟨e0, by simp, by simp [pairColor]⟩
  · exact ⟨e1, by simp, by simp [pairColor, h01.symm, h12]⟩
  · exact ⟨e0, by simp, by simp [pairColor]⟩
  · exact ⟨e1, by simp, by simp [pairColor, h01.symm, h13]⟩
  · exact ⟨e0, by simp, by simp [pairColor]⟩

omit [Fintype E] in
private lemma pairColor_sep_ne {e0 e1 e2 e3 : E}
    (h01 : e0 ≠ e1) (h02 : e0 ≠ e2) (h03 : e0 ≠ e3)
    (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
    {e f : E} (he : e ∈ ({e0, e1, e2, e3} : Finset E))
    (hf : f ∈ ({e0, e1, e2, e3} : Finset E)) (hne : e ≠ f) :
    sep (fun _ : Fin 3 => (1 : ℝ) / 3) (pairColor e0 e1 e2 e3) e f = 2 / 3 := by
  simp only [mem_insert, mem_singleton] at he hf
  rcases he with rfl | rfl | rfl | rfl <;>
    rcases hf with rfl | rfl | rfl | rfl <;>
    first
    | exact (hne rfl).elim
    | (simp [sep, rate, Fin.sum_univ_three, pairColor, diff,
        h01, h02, h03, h12, h13, h23,
        h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]; norm_num)

theorem marked_two (hq : Quartic g) (hn : Fintype.card V = 2) : Marked g := by
  obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.mp (show (univ : Finset V).card = 2 from hn)
  have hV : ∀ w : V, w = a ∨ w = b := fun w => by
    have hw : w ∈ ({a, b} : Finset V) := huniv ▸ mem_univ w
    simpa [mem_insert, mem_singleton] using hw
  have hstar : ∀ v : V, star g v = star g a := fun v => by
    ext e
    rw [star_mem_two hab hV v e, star_mem_two hab hV a e]
  obtain ⟨e0, e1, e2, e3, h01, h02, h03, h12, h13, h23, heq⟩ :=
    card_eq_four (hq.degree a)
  intro A B hAB
  refine ⟨Fin 3, inferInstance, fun _ => (1 : ℝ) / 3, pairColor e0 e1 e2 e3,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    norm_num
  · norm_num [Fin.sum_univ_three]
  · intro i v
    rw [hstar v, heq, pairColor_sum h01 h02 h03 h12 h13 h23 i]
    exact ⟨1, rfl⟩
  · letI : Nonempty V := ⟨a⟩
    intro α _ labels f hc hf
    refine Ordered.colorRank (g := g) (x := pairColor e0 e1 e2 e3)
      (p := fun _ : Fin 3 => (1 : ℝ)/3) ?_ (by intro _; norm_num) labels f hc hf
    refine ⟨univ, fun _ => 0, fun z hz i j => hz (i, j) (mem_univ _), ?_⟩
    intro e _
    have hloss : ∀ i : Fin 3,
        loss g (pairColor e0 e1 e2 e3 i) univ (fun _ => 0) e = 0 := by
      intro i
      rw [loss]
      refine sum_eq_zero fun c _ => ?_
      rw [if_neg]
      rintro ⟨z, hz, hfirst⟩
      obtain ⟨d, hd, hdc⟩ := pairColor_hit h01 h02 h12 h13 i c
      have hdm : d ∈ color (pairColor e0 e1 e2 e3 i) c := by
        simpa [color] using hdc
      have hzd : z (g d).1 = z (g d).2 := hz d hdm
      have hne : (g d).1 ≠ (g d).2 :=
        (star_mem_two hab hV a d).mp (heq ▸ hd)
      have hzab : z a = z b := by
        rcases hV (g d).1 with h1 | h1 <;> rcases hV (g d).2 with h2 | h2
        · exact (hne (h1.trans h2.symm)).elim
        · simpa [h1, h2] using hzd
        · simpa [h1, h2] using hzd.symm
        · exact (hne (h1.trans h2.symm)).elim
      have hze : z e.1 = z e.2 := by
        rcases hV e.1 with h1 | h1 <;> rcases hV e.2 with h2 | h2 <;>
          simp [h1, h2, hzab]
      exact hfirst.1 hze
    simp_rw [hloss, mul_zero, sum_const_zero]
    norm_num
  · intro v
    obtain ⟨hA, hB, hne⟩ := hAB v
    rw [hstar v, heq] at hA hB
    exact pairColor_sep_ne h01 h02 h03 h12 h13 h23 hA hB hne
  · intro v e he f hf
    rw [hstar v, heq] at he hf
    by_cases hne : e = f
    · subst hne
      simp [sep, rate, diff]
      norm_num
    · rw [pairColor_sep_ne h01 h02 h03 h12 h13 h23 he hf hne]

#print axioms marked_two

end RailBridge.Paired

/-!
# Quartic multigraph of a half-integral subtour point

A half-integral subtour point gives a multigraph without loops and with degree four.
The degree sum at each vertex gives a star of size four.
-/

namespace RailBridge.Paired
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u v : V} {r s : E}

omit [DecidableEq E] in
private lemma star_card_of_degree (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 4 * ∑ w, q w) (v : V) :
    (star g v).card = 4 := by
  have hv := hd (fun w => if w = v then 1 else 0)
  have hsum : (star g v).card =
      ∑ e, ((if (g e).1 = v then 1 else 0) + (if (g e).2 = v then 1 else 0)) := by
    rw [star, card_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h1 : (g e).1 = v <;> by_cases h2 : (g e).2 = v
    · exact ((hl e) (h1.trans h2.symm)).elim
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [hsum, hv]
  simp

open FractionalCuts in
/-- Each half-integral subtour point is the graph point of a quartic multigraph. -/
theorem half_quartic [Nontrivial V] {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ)) :
    ∃ (B : Type) (_ : Fintype B) (G : B → V × V), Quartic G ∧
      (∀ e, (G e).1 ≠ (G e).2) ∧ x = graphPoint 4 G := by
  obtain ⟨B, _, G, hl, hd, hc, hxG⟩ := RailBridge.TwoPort.half_graph hx hh
  exact ⟨B, inferInstance, G, ⟨star_card_of_degree hl hd, hc⟩, hl, hxG⟩

#print axioms half_quartic

end RailBridge.Paired
