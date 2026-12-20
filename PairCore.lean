import PairLift
import PairBase

/-!
# Remove loops from a quartic graph

No star contains a loop.
A loop adds zero to each cut boundary.
Thus the graph without loops keeps each star, each cut boundary, and the simple graph bound.
-/

namespace RailBridge.Paired
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u v : V} {r s : E}

omit [Fintype V] in
private theorem star_trim_image (v : V) :
    (star (fun e : {e : E // (g e).1 ≠ (g e).2} => g e.1) v).image Subtype.val =
      star g v := by
  ext e
  simp only [mem_image, star, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨e', _⟩, h, rfl⟩
    exact h
  · intro h
    have hne : (g e).1 ≠ (g e).2 := by
      intro heq
      rw [heq] at h
      exact h rfl
    exact ⟨⟨e, hne⟩, h, rfl⟩

omit [Fintype V] in
private theorem boundary_trim (f : V → Bool) :
    boundary (fun e : {e : E // (g e).1 ≠ (g e).2} => g e.1) f = boundary g f := by
  unfold boundary
  rw [← sum_image (f := fun e => jump (f (g e).1) (f (g e).2))
    (g := Subtype.val) (fun _ _ _ _ h => Subtype.val_injective h)]
  refine sum_subset (subset_univ _) fun e _ he => ?_
  have heq : (g e).1 = (g e).2 := by
    by_contra hne
    exact he (mem_image.mpr ⟨⟨e, hne⟩, mem_univ _, rfl⟩)
  simp [jump, heq]

omit [Fintype V] in
/-- The graph without loops keeps `Quartic` and the simple bound on stars. -/
theorem trim_graph (hq : Quartic g)
    (hs : ∀ a b : V, a ≠ b → (star g a ∩ star g b).card ≤ 1) :
    let H := fun e : {e : E // (g e).1 ≠ (g e).2} => g e.1
    Quartic H ∧ (∀ a b : V, a ≠ b → (star H a ∩ star H b).card ≤ 1) := by
  intro H
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v
    rw [← card_image_of_injective _ Subtype.val_injective, star_trim_image, hq.degree v]
  · intro f hf
    rw [boundary_trim]
    exact hq.cuts f hf
  · intro a b hab
    rw [← card_image_of_injective _ Subtype.val_injective,
      image_inter _ _ Subtype.val_injective,
      star_trim_image, star_trim_image]
    exact hs a b hab

#print axioms trim_graph

end RailBridge.Paired

/-!
# Extension of a distribution to loop edges

All stars exclude loops.
This module gives the value `false` to each loop edge.
This extension keeps the parity and the separation rates of all non-loop edges.
A `FirstMiss` on the full graph gives a `FirstMiss` on the graph with no loops.
-/

namespace RailBridge.Paired
open Finset

section
variable {V E : Type} [DecidableEq V] {g : E → V × V}

private def ext (g : E → V × V) (y : {e : E // (g e).1 ≠ (g e).2} → Bool) (e : E) : Bool :=
  if h : (g e).1 ≠ (g e).2 then y ⟨e, h⟩ else false

private lemma sep_ext {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (x : Ω → {e : E // (g e).1 ≠ (g e).2} → Bool)
    (e f : {e : E // (g e).1 ≠ (g e).2}) :
    sep p (fun i => ext g (x i)) e.1 f.1 = sep p x e f := by
  simp only [sep, rate, ext, dif_pos e.2, dif_pos f.2]

variable [Fintype E]

private lemma nonloop_of_mem_star {e : E} {v : V} (he : e ∈ star g v) :
    (g e).1 ≠ (g e).2 := by
  intro h
  simp [star, h] at he

private lemma parity_ext {y : {e : E // (g e).1 ≠ (g e).2} → Bool}
    (h : Parity (fun e : {e : E // (g e).1 ≠ (g e).2} => g e.1) y) :
    Parity g (ext g y) := by
  intro v
  have hsum :
      ∑ e ∈ star g v, (ext g y e).toNat =
        ∑ e ∈ star (fun e : {e : E // (g e).1 ≠ (g e).2} => g e.1) v, (y e).toNat := by
    refine (sum_bij (fun (e : {e : E // (g e).1 ≠ (g e).2}) _ => e.1) ?_ ?_ ?_ ?_).symm
    · intro e he
      simpa [star] using he
    · intro e₁ _ e₂ _ h12
      exact Subtype.ext h12
    · intro e he
      exact ⟨⟨e, nonloop_of_mem_star he⟩, by simpa [star] using he, rfl⟩
    · intro e _
      simp [ext, e.2]
  rw [hsum]
  exact h v

private lemma firstMiss_drop {y : {e : E // (g e).1 ≠ (g e).2} → Bool} {b : Bool}
    {F : Finset (V × V)} {k : V × V → ℕ} {e : V × V}
    (h : FirstMiss g (color (ext g y) b) F k e) :
    FirstMiss (fun a : {a : E // (g a).1 ≠ (g a).2} => g a.1) (color y b) F k e := by
  obtain ⟨z, hz, hfirst⟩ := h
  refine ⟨z, ?_, hfirst⟩
  intro a ha
  apply hz a.1
  simp only [color, mem_filter, mem_univ, true_and] at ha ⊢
  simpa [ext, a.2] using ha

open scoped Classical in
private lemma loss_drop {y : {e : E // (g e).1 ≠ (g e).2} → Bool}
    {F : Finset (V × V)} {k : V × V → ℕ} {e : V × V} :
    loss g (ext g y) F k e ≤
      loss (fun a : {a : E // (g a).1 ≠ (g a).2} => g a.1) y F k e := by
  refine sum_le_sum fun b _ => ?_
  by_cases h : FirstMiss g (color (ext g y) b) F k e
  · rw [if_pos h, if_pos (firstMiss_drop h)]
  · rw [if_neg h]
    split_ifs <;> norm_num

end

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u v : V} {r s : E}

omit [Fintype V] [DecidableEq E] in
theorem mark_drop (hm : Marked (fun e : {e : E // (g e).1 ≠ (g e).2} => g e.1)) :
    Marked g := by
  intro A B hAB
  let A' : V → {e : E // (g e).1 ≠ (g e).2} := fun v => ⟨A v, nonloop_of_mem_star (hAB v).1⟩
  let B' : V → {e : E // (g e).1 ≠ (g e).2} := fun v => ⟨B v, nonloop_of_mem_star (hAB v).2.1⟩
  have hA'B' : ∀ v,
      A' v ∈ star (fun e : {e : E // (g e).1 ≠ (g e).2} => g e.1) v ∧
      B' v ∈ star (fun e : {e : E // (g e).1 ≠ (g e).2} => g e.1) v ∧
      A' v ≠ B' v := fun v => by
    refine ⟨by simpa [star, A'] using (hAB v).1, by simpa [star, B'] using (hAB v).2.1, ?_⟩
    intro heq
    exact (hAB v).2.2 (congrArg Subtype.val heq)
  obtain ⟨Ω, inst, p, x, hp0, hp1, hpar, ⟨F, k, hconn, hord⟩, hsep, hbound⟩ := hm A' B' hA'B'
  refine ⟨Ω, inst, p, fun i => ext g (x i), hp0, hp1, fun i => parity_ext (hpar i),
    ⟨F, k, hconn, ?_⟩, ?_, ?_⟩
  · intro e he
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left loss_drop (hp0 i)).trans (hord e he)
  · intro v
    exact (sep_ext p x (A' v) (B' v)).trans (hsep v)
  · intro v e he f hf
    let e' : {e : E // (g e).1 ≠ (g e).2} := ⟨e, nonloop_of_mem_star he⟩
    let f' : {e : E // (g e).1 ≠ (g e).2} := ⟨f, nonloop_of_mem_star hf⟩
    rw [sep_ext p x e' f']
    exact hbound v e' (by simpa [star, e'] using he) f' (by simpa [star, f'] using hf)

#print axioms mark_drop

end RailBridge.Paired

/-!
# Absence of parallel edges in a minimal obstruction

A graph with no marked distribution reduces to a graph with the same defect
and no parallel edges. The edge type contains the loops from the merges.
-/

namespace RailBridge.Paired
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u v : V} {r s : E}


private theorem paired_core_aux [Nontrivial V] (n : ℕ) (hn : Fintype.card V ≤ n)
    (hq : Quartic g) (hm : ¬ Marked g) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Nontrivial W) (G : E → W × W),
      Fintype.card W ≤ Fintype.card V ∧ Quartic G ∧ ¬ Marked G ∧
      (∀ a b : W, a ≠ b → (star G a ∩ star G b).card ≤ 1) := by
  induction n generalizing V with
  | zero => have := Fintype.one_lt_card (α := V); omega
  | succ n ih =>
    have hgt : 2 < Fintype.card V := by
      have := Fintype.one_lt_card (α := V)
      by_contra! hle
      exact hm (marked_two hq (by omega))
    by_cases hs : ∀ a b : V, a ≠ b → (star g a ∩ star g b).card ≤ 1
    · exact ⟨V, inferInstance, inferInstance, inferInstance, g, le_rfl, hq, hm, hs⟩
    simp only [not_forall, not_le, _root_.not_imp] at hs
    obtain ⟨u, v, h, huv⟩ := hs
    obtain ⟨r, hr, s, hs, hrs⟩ := Finset.one_lt_card.mp huv
    have hp := no_extra hq h hgt hrs hr hs
    have hc : Fintype.card (Rest v) = Fintype.card V - 1 := by
      simp [Rest]
    haveI : Nontrivial (Rest v) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨W, _, _, _, G, hw, hq', hm', hs'⟩ :=
      ih (V := Rest v) (by omega) (merge_quartic hq h hrs hp)
        (fun hh => hm (marked_lift hq h hrs hp hh))
    exact ⟨W, inferInstance, inferInstance, inferInstance, G, by omega, hq', hm', hs'⟩

/-- Each obstruction gives a simple obstruction on no more vertices. -/
theorem simple_core [Nontrivial V] (hq : Quartic g) (hm : ¬ Marked g) :
    ∃ (W B : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Nontrivial W)
      (_ : Fintype B) (_ : DecidableEq B) (G : B → W × W),
      Fintype.card W ≤ Fintype.card V ∧ Quartic G ∧ (∀ e, (G e).1 ≠ (G e).2) ∧
      (∀ a b : W, a ≠ b → (star G a ∩ star G b).card ≤ 1) ∧ ¬ Marked G := by
  obtain ⟨W, _, _, _, G, hw, hq', hm', hs⟩ :=
    paired_core_aux (Fintype.card V) le_rfl hq hm
  have ht := trim_graph hq' hs
  exact ⟨W, {e : E // (G e).1 ≠ (G e).2}, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun e => G e.1, hw, ht.1, fun e => e.2, ht.2,
    fun hh => hm' (mark_drop hh)⟩

open FractionalCuts in
/-- A construction for simple graphs of at most the initial order suffices. -/
theorem half_tours_of_simple [Nontrivial V] {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (hs : ∀ {W B : Type} [Fintype W] [DecidableEq W] [Nontrivial W]
      [Fintype B] [DecidableEq B] (G : B → W × W),
      Fintype.card W ≤ Fintype.card V → Quartic G → (∀ e, (G e).1 ≠ (G e).2) →
      (∀ a b : W, a ≠ b → (star G a ∩ star G b).card ≤ 1) → Marked G) (o : V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, TSPRealTours.IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * TSPRealTours.pathCost c o (l i) o) ≤ (4 / 3 - 1 / (3 * (Fintype.card V : ℝ))) *
        FractionalCuts.objective c x := by
  classical
  obtain ⟨B, _, G, hq, hG⟩ := half_quartic hx hh
  rw [hG]
  apply marked_tours hq _ o
  by_contra hm
  obtain ⟨W, D, _, _, _, _, _, H, hw, hq', hl, hp, hm'⟩ := simple_core hq hm
  exact hm' (hs H hw hq' hl hp)

#print axioms simple_core
#print axioms half_tours_of_simple

end RailBridge.Paired
