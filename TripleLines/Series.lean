import TripleLines.Insertion

/-!
# A strict tour bound beyond the cubic cut conditions
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {k : E → Fin 4} {P : Finset E} {S : Finset V}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem fourth (a b c : Fin 4) : ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  revert a b c
  decide

omit [Fintype V] in
private theorem left_four (k : E → Fin 4) (S : Finset V) (h : (border g S).card = 6)
    {a : Fin 4} (hc : ∀ d, (edges k d ∩ border g S).card = if d = a then 0 else 2)
    {d : Fin 4} (hd : d ≠ a) : ((univ.filter fun e => k e ≠ d) ∩ border g S).card = 4 := by
  have hb := other_three k (border g S) d
  rw [hc,if_neg hd] at hb
  omega

/-- Three even shores of width six force a triple with three shores of width four
unless a triple already has a cut of size at most two. -/
theorem no_wide_partition (hp : Proper g k) {U W : Finset V} (hd : Disjoint U W)
    (hu : Even U.card) (hw : Even W.card) (h₁ : (border g U).card = 6)
    (h₂ : (border g W).card = 6) (h₃ : (border g (U ∪ W)).card = 6) :
    ¬ WideTriples g k := by
  intro ht
  obtain ⟨a,ha⟩ := missed_color hp ht hu h₁
  obtain ⟨b,hb⟩ := missed_color hp ht hw h₂
  have hev : Even (U ∪ W).card := by rw [card_union_of_disjoint hd]; exact hu.add hw
  obtain ⟨c,hc⟩ := missed_color hp ht hev h₃
  obtain ⟨d,da,db,dc⟩ := fourth a b c
  exact (ht d).2 U W hd h₂ (left_four k W h₂ hb db) (left_four k U h₁ ha da)
    (left_four k _ h₃ hc dc)

#print axioms no_wide_partition

end

/-! ## Two consecutive insertions -/

section

open Branch

variable {V E : Type} [Fintype V] [Fintype E]
    {g : E ⊕ Fin 3 → V × V} {p : Fin 3 → E ⊕ Fin 3 → Bool}

abbrev NewLinks (E : Type) := E ⊕ Cell ⊕ Fin 3

/-- The links at the first end of each of the three edges come last. -/
def again (E : Type) : NewLinks E ⊕ Fin 3 ≃ E ⊕ Fin 3 × Bool ⊕ Cell where
  toFun
    | .inl (.inl e) => .inl e
    | .inl (.inr (.inl c)) => .inr (.inr c)
    | .inl (.inr (.inr i)) => .inr (.inl (i,true))
    | .inr i => .inr (.inl (i,false))
  invFun
    | .inl e => .inl (.inl e)
    | .inr (.inl (i,false)) => .inr i
    | .inr (.inl (i,true)) => .inl (.inr (.inr i))
    | .inr (.inr c) => .inl (.inr (.inl c))
  left_inv := by rintro ((e|c|i)|i) <;> rfl
  right_inv := by rintro (e|⟨i,_|_⟩|c) <;> rfl

def second (g : E ⊕ Fin 3 → V × V) := extend g corners across ∘ again E

def series (g : E ⊕ Fin 3 → V × V) := extend (second g) corners across

theorem series_rows (ht : SixRows g p) (hm : ∀ j, PathSubtour.Nonconstant (ports p j))
    (hr : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 4 * ∑ x, q x) :
    (∃ x, SixRows (series g) x) ∧
      ∀ q : (V ⊕ Hub) ⊕ Hub → ℕ, (∑ e, (q (series g e).1 + q (series g e).2)) =
        4 * ∑ u, q u := by
  obtain ⟨r,hr₁,h₁⟩ := ht.insert_three hm
  have h' : SixRows (second g) (fun j => extendRows p r j ∘ again E) :=
    hr₁.reindex (again E)
  obtain ⟨r',hr₂,h₂⟩ := h'.insert_three (links_mixed hm r false)
  refine ⟨⟨_,hr₂⟩,h₂.regular ?_⟩
  intro q
  have h := h₁.regular hr q
  rw [← Equiv.sum_comp (again E)] at h
  exact h

omit [Fintype V] [Fintype E] in
theorem series_loopless (hl : ∀ e, (g e).1 ≠ (g e).2) :
    ∀ e, (series g e).1 ≠ (series g e).2 := by
  have hi (e) : (corners e).1 ≠ (corners e).2 := by simp [corners]
  exact extend_loopless (g := second g) (fun e => extend_loopless hl hi across (again E e)) hi across

#print axioms series_rows

abbrev SeriesEdge (E : Type) := NewLinks E ⊕ Fin 3 × Bool ⊕ Cell

theorem series_no_wide [DecidableEq V] [DecidableEq E] {k : SeriesEdge E → Fin 4}
    (hp : Proper (series g) k) : ¬ WideTriples (series g) k := by
  let U : Finset ((V ⊕ Hub) ⊕ Hub) := ((∅ : Finset V).disjSum univ).disjSum ∅
  let W : Finset ((V ⊕ Hub) ⊕ Hub) := (∅ : Finset (V ⊕ Hub)).disjSum univ
  have hd : Disjoint U W := by
    rw [disjoint_left]
    rintro ((x|x)|x) <;> simp [U,W]
  have hu : Even U.card := by simp [U,Hub]; decide
  have hw : Even W.card := by simp [W,Hub]; decide
  apply no_wide_partition hp hd hu hw
  all_goals
    simp [border,card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
      series,second,extend,again,side,across,corners,U,W,Cell,Hub]

#print axioms series_no_wide

end

/-! ## A strict tour bound beyond the two cubic cut hypotheses -/

section

open Branch TSPRealTours FractionalCuts

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E ⊕ Fin 3 → V × V} {k : E ⊕ Fin 3 → Fin 4}

/-- The same graph has six rows with four spare edges and has no proper coloring
with the two cubic cut properties. The three initial edges need distinct colors. -/
theorem beyond_coloring (hp : Proper g k) (hw : WideTriples g k)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hk : Function.Injective (fun i => k (.inr i))) :
    SubtourFeasible (graphPoint 4 (series g)) ∧
    (∀ c, Proper (series g) c → ¬ WideTriples (series g) c) ∧
    ∃ x, SixRows (series g) x := by
  have hg := hw.quartic hp
  have ht := Reserve.rows (hw.reserve hp (g (.inr 0)).1) hg hp
  obtain ⟨⟨x,hx⟩,hr⟩ := series_rows ht (three_colors hk) (hg.regular hl)
  exact ⟨hx.feasible (series_loopless hl) hr,fun _ => series_no_wide,x,hx⟩

/-- The strict ratio holds even though no choice of the four colors
can meet the cubic cut hypotheses on the new graph. -/
theorem series_strict (hp : Proper g k) (hw : WideTriples g k)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hk : Function.Injective (fun i => k (.inr i)))
    (u : (V ⊕ Hub) ⊕ Hub) :
    let n := Fintype.card ((V ⊕ Hub) ⊕ Hub)
    ∃ L : Fin n × Fin 3 × Bool → List ((V ⊕ Hub) ⊕ Hub), (∀ i, IsTour u (L i)) ∧
      ∀ c : ((V ⊕ Hub) ⊕ Hub) → ((V ⊕ Hub) ⊕ Hub) → ℝ,
      (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c u (L i) u) / (6 * (n : ℝ)) ≤
        (4/3 - 2/(3 * (n : ℝ))) * objective c (graphPoint 4 (series g)) := by
  letI : Nontrivial ((V ⊕ Hub) ⊕ Hub) := ⟨.inr (false,0),.inr (true,0),by simp⟩
  obtain ⟨x,hx⟩ := (beyond_coloring hp hw hl hk).2.2
  apply hx.strict _ _ u
  · have hall := hp.even 0 (fun _ => 1) (by intro _ _; rfl)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at hall
    have h := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hall
    simp [Hub,even_iff_two_dvd]
    omega
  have he := Turns.four_count (hw.quartic hp) hl
  simp [SeriesEdge,NewLinks,Hub,Cell] at he ⊢
  omega

#print axioms beyond_coloring
#print axioms series_strict

end

end
end RailBridge.PairRank
