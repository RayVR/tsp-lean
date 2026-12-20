import CoreWalk

/-!
# Color change at a vertex in `V ∖ K`

Each edge has one or two endpoints in `K`.
At a vertex `v ∉ K`, interchange one edge of `R` and one edge of `B`.
The union of the two edge sets does not change.
The two edge sets stay disjoint from each other and from `inside g K`.
Each vertex in `V ∖ K` keeps two edges of each color.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] [DecidableEq E] in
private lemma outside_vertex_eq {K : Finset V}
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    {u v : V} (hu : u ∉ K) (hv : v ∉ K) {e : E}
    (heu : e ∈ border g {u}) (hev : e ∈ border g {v}) : u = v := by
  simp only [mem_border, mem_singleton] at heu hev
  rcases hi e with h1 | h2
  · have h1u : (g e).1 ≠ u := fun h => hu (h ▸ h1)
    have h1v : (g e).1 ≠ v := fun h => hv (h ▸ h1)
    have h2u : (g e).2 = u := by tauto
    have h2v : (g e).2 = v := by tauto
    exact h2u.symm.trans h2v
  · have h2u : (g e).2 ≠ u := fun h => hu (h ▸ h2)
    have h2v : (g e).2 ≠ v := fun h => hv (h ▸ h2)
    have h1u : (g e).1 = u := by tauto
    have h1v : (g e).1 = v := by tauto
    exact h1u.symm.trans h1v

omit [Fintype V] in
private lemma card_exchange_inter_border {K : Finset V} {S : Finset E}
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (hs : ∀ u ∉ K, (S ∩ border g {u}).card = 2)
    {x y : E} {v : V} (hv : v ∉ K)
    (hxS : x ∈ S) (hyS : y ∉ S)
    (hxv : x ∈ border g {v}) (hyv : y ∈ border g {v}) :
    ∀ u ∉ K, (insert y (S.erase x) ∩ border g {u}).card = 2 := by
  intro u hu
  by_cases huv : u = v
  · subst huv
    have heq : insert y (S.erase x) ∩ border g {u} = insert y ((S ∩ border g {u}).erase x) := by
      ext e
      simp only [mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hne, heS⟩, heu⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, heS, heu⟩
      · rintro (rfl | ⟨hne, heS, heu⟩)
        · exact ⟨Or.inl rfl, hyv⟩
        · exact ⟨Or.inr ⟨hne, heS⟩, heu⟩
    have hy_not : y ∉ (S ∩ border g {u}).erase x := fun h =>
      hyS (mem_inter.mp (mem_erase.mp h).2).1
    rw [heq, card_insert_of_not_mem hy_not, card_erase_of_mem (mem_inter.mpr ⟨hxS, hxv⟩), hs u hu]
  · have hxu : x ∉ border g {u} := fun h => huv (outside_vertex_eq hi hu hv h hxv)
    have hyu : y ∉ border g {u} := fun h => huv (outside_vertex_eq hi hu hv h hyv)
    have heq : insert y (S.erase x) ∩ border g {u} = S ∩ border g {u} := by
      ext e
      simp only [mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨_, heS⟩, heu⟩
        · exact absurd heu hyu
        · exact ⟨heS, heu⟩
      · rintro ⟨heS, heu⟩
        exact ⟨Or.inr ⟨fun h => hxu (h ▸ heu), heS⟩, heu⟩
    rw [heq, hs u hu]

omit [Fintype V] in
/-- Interchange one edge of `R` and one edge of `B` at a vertex `v ∉ K`. -/
theorem exchange_ports (K : Finset V) (R B : Finset E)
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (hr : ∀ v ∉ K, (R ∩ border g {v}).card = 2)
    (hb : ∀ v ∉ K, (B ∩ border g {v}).card = 2)
    (hRB : Disjoint R B)
    (hRF : Disjoint R (inside g K)) (hBF : Disjoint B (inside g K))
    (x y : E) (v : V) (hv : v ∉ K)
    (hx : x ∈ R ∩ border g {v}) (hy : y ∈ B ∩ border g {v}) :
    let R' := insert y (R.erase x)
    let B' := insert x (B.erase y)
    R' ∪ B' = R ∪ B ∧ Disjoint R' B' ∧
    Disjoint R' (inside g K) ∧ Disjoint B' (inside g K) ∧
    (∀ u ∉ K, (R' ∩ border g {u}).card = 2) ∧ (∀ u ∉ K, (B' ∩ border g {u}).card = 2) := by
  obtain ⟨hxR, hxv⟩ := mem_inter.mp hx
  obtain ⟨hyB, hyv⟩ := mem_inter.mp hy
  have hxB : x ∉ B := disjoint_left.mp hRB hxR
  have hyR : y ∉ R := disjoint_right.mp hRB hyB
  have hxy : x ≠ y := fun h => hyR (h ▸ hxR)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext e
    simp only [mem_union, mem_insert, mem_erase]
    by_cases h1 : e = x <;> by_cases h2 : e = y <;> simp [h1, h2, hxR, hyB]
  · rw [disjoint_left]
    intro e heR' heB'
    simp only [mem_insert, mem_erase] at heR' heB'
    rcases heR' with rfl | ⟨hne, heR⟩
    · rcases heB' with h | ⟨h, _⟩
      · exact hxy h.symm
      · exact h rfl
    · rcases heB' with rfl | ⟨_, heB⟩
      · exact hne rfl
      · exact disjoint_left.mp hRB heR heB
  · exact disjoint_insert_left.mpr ⟨disjoint_left.mp hBF hyB, hRF.mono_left (erase_subset x R)⟩
  · exact disjoint_insert_left.mpr ⟨disjoint_left.mp hRF hxR, hBF.mono_left (erase_subset y B)⟩
  · exact card_exchange_inter_border hi hr hv hxR hyR hxv hyv
  · exact card_exchange_inter_border hi hb hv hyB hxB hyv hxv

#print axioms exchange_ports


/-!
# Exchange two visits at a vertex

An admissible pair of maps agrees on the core.
The first map is constant on red edges and the second on blue edges.
Each map is constant on the edges of the first walk in the core.
-/

def follows (g : E → V × V) (K : Finset V) (R B A : Finset E)
    (p : (V → ZMod 2) × (V → ZMod 2)) : Prop :=
  (∀ v ∈ K, p.1 v = p.2 v) ∧
  (∀ e ∈ R, p.1 (g e).1 = p.1 (g e).2) ∧
  (∀ e ∈ B, p.2 (g e).1 = p.2 (g e).2) ∧
  (∀ e ∈ A, p.1 (g e).1 = p.1 (g e).2)

omit [Fintype V] in
theorem double_sum (K : Finset V) (R B A : Finset E)
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (hr : ∀ v ∉ K, (R ∩ border g {v}).card = 2)
    (hRB : Disjoint R B) (hRA : Disjoint R A) (hBA : Disjoint B A)
    (he : EvenState g (R ∪ B ∪ A))
    (u w : V → ZMod 2) (huw : ∀ v ∈ K, u v = w v) :
    (∑ e ∈ R, (u (g e).1 + u (g e).2)) +
      (∑ e ∈ B, (w (g e).1 + w (g e).2)) +
      (∑ e ∈ A, (w (g e).1 + w (g e).2)) = 0 := by
  have hw := he w
  rw [sum_union (disjoint_union_left.mpr ⟨hRA, hBA⟩), sum_union hRB] at hw
  have hz := port_parity K R hi hr (u - w) (fun v hv => sub_eq_zero.mpr (huw v hv))
  simp only [Pi.sub_apply, sub_add_sub_comm, sum_sub_distrib, sub_eq_zero] at hz
  rw [hz]
  exact hw

#print axioms double_sum

/-!
# Equal values after an edge exchange

The first two maps `p` follow the initial edge sets and have different values at `v`.
The second two maps `q` follow the edge sets after the exchange of `x` and `y` at `v`.
Then `q` has equal values at `v` and follows the initial edge sets.
-/

omit [Fintype V] [DecidableEq E] in
private lemma border_endpoints {K : Finset V}
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K) {v : V} (hv : v ∉ K) {e : E}
    (he : e ∈ border g {v}) :
    ((g e).1 ∈ K ∧ (g e).2 = v) ∨ ((g e).2 ∈ K ∧ (g e).1 = v) := by
  rw [mem_border, mem_singleton, mem_singleton] at he
  rcases hi e with h1 | h2
  · have hne : (g e).1 ≠ v := fun h => hv (h ▸ h1)
    exact Or.inl ⟨h1, by_contra fun h => he (iff_of_false hne h)⟩
  · have hne : (g e).2 ≠ v := fun h => hv (h ▸ h2)
    exact Or.inr ⟨h2, by_contra fun h => he (iff_of_false h hne)⟩

omit [Fintype V] in
private lemma color_sum {K : Finset V} {S : Finset E}
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    {z : E} {v : V} (hv : v ∉ K) (hz : z ∈ S ∩ border g {v})
    {f g₁ g₂ : V → ZMod 2}
    (hK : ∀ t ∈ K, g₁ t = g₂ t)
    (hf : ∀ e ∈ S, f (g e).1 = f (g e).2)
    (hg₁ : ∀ e ∈ S.erase z, g₁ (g e).1 = g₁ (g e).2)
    (hg₂ : g₂ (g z).1 = g₂ (g z).2) :
    (∑ e ∈ S, (f (g e).1 * g₁ (g e).1 + f (g e).2 * g₁ (g e).2)) =
      f v * (g₁ v + g₂ v) := by
  obtain ⟨hzS, hzb⟩ := mem_inter.mp hz
  rw [sum_eq_single z]
  · rcases border_endpoints hi hv hzb with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · have hfz : f (g z).1 = f v := by rw [hf z hzS, h2]
      have hgz : g₁ (g z).1 = g₂ v := by rw [hK _ h1, hg₂, h2]
      rw [hfz, hgz, h2]
      ring
    · have hfz : f (g z).2 = f v := by rw [← hf z hzS, h1]
      have hgz : g₁ (g z).2 = g₂ v := by rw [hK _ h2, ← hg₂, h1]
      rw [hfz, hgz, h1]
      ring
  · intro e heS hne
    rw [hf e heS, hg₁ e (mem_erase.mpr ⟨hne, heS⟩)]
    exact zmod_two_double _
  · intro h
    exact (h hzS).elim

omit [Fintype V] in
/-- Show that `q` follows the initial edge sets and has equal values at `v`. -/
theorem merge_follows (K : Finset V) (R B A : Finset E)
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (hr : ∀ v ∉ K, (R ∩ border g {v}).card = 2)
    (hRB : Disjoint R B) (hRA : Disjoint R A) (hBA : Disjoint B A)
    (ha : A ⊆ inside g K)
    (he : EvenState g (R ∪ B ∪ A))
    (x y : E) (v : V) (hv : v ∉ K)
    (hx : x ∈ R ∩ border g {v}) (hy : y ∈ B ∩ border g {v})
    (p q : (V → ZMod 2) × (V → ZMod 2)) (hp : follows g K R B A p)
    (hd : p.1 v ≠ p.2 v)
    (hq : follows g K (insert y (R.erase x)) (insert x (B.erase y)) A q) :
    follows g K R B A q ∧ q.1 v = q.2 v := by
  have huw : ∀ t ∈ K, (p.1 * q.1) t = (p.2 * q.2) t := fun t ht => by
    simp only [Pi.mul_apply, hp.1 t ht, hq.1 t ht]
  have hsum := double_sum K R B A hi hr hRB hRA hBA he (p.1 * q.1) (p.2 * q.2) huw
  have hR : (∑ e ∈ R, ((p.1 * q.1) (g e).1 + (p.1 * q.1) (g e).2)) =
      p.1 v * (q.1 v + q.2 v) :=
    color_sum hi hv hx hq.1 hp.2.1
      (fun e heR => hq.2.1 e (mem_insert_of_mem heR))
      (hq.2.2.1 x (mem_insert_self x _))
  have hB : (∑ e ∈ B, ((p.2 * q.2) (g e).1 + (p.2 * q.2) (g e).2)) =
      p.2 v * (q.2 v + q.1 v) :=
    color_sum hi hv hy (fun t ht => (hq.1 t ht).symm) hp.2.2.1
      (fun e heB => hq.2.2.1 e (mem_insert_of_mem heB))
      (hq.2.1 y (mem_insert_self y _))
  have hA : (∑ e ∈ A, ((p.2 * q.2) (g e).1 + (p.2 * q.2) (g e).2)) = 0 := by
    refine sum_eq_zero fun e heA => ?_
    obtain ⟨h1, h2⟩ := mem_inside.mp (ha heA)
    simp only [Pi.mul_apply, ← hp.1 _ h1, ← hp.1 _ h2, ← hq.1 _ h1, ← hq.1 _ h2,
      hp.2.2.2 e heA, hq.2.2.2 e heA]
    exact zmod_two_double _
  rw [hR, hB, hA, add_zero] at hsum
  have hprod : (p.1 v + p.2 v) * (q.1 v + q.2 v) = 0 := by
    linear_combination hsum
  have hadd : ∀ a b : ZMod 2, a + b = 0 → a = b := fun a b h => by
    rw [← add_zero a, ← zmod_two_double b, ← add_assoc, h, zero_add]
  have hne : p.1 v + p.2 v ≠ 0 := mt (hadd _ _) hd
  have hqv : q.1 v = q.2 v := hadd _ _ ((mul_eq_zero.mp hprod).resolve_left hne)
  have hq_border : ∀ e ∈ border g {v}, q.1 (g e).1 = q.2 (g e).1 ∧ q.1 (g e).2 = q.2 (g e).2 := by
    intro e heB
    rcases border_endpoints hi hv heB with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact ⟨hq.1 _ h1, h2 ▸ hqv⟩
    · exact ⟨h1 ▸ hqv, hq.1 _ h2⟩
  refine ⟨⟨hq.1, ?_, ?_, hq.2.2.2⟩, hqv⟩
  · intro e heR
    by_cases hex : e = x
    · subst hex
      obtain ⟨h1, h2⟩ := hq_border e (mem_inter.mp hx).2
      rw [h1, h2]
      exact hq.2.2.1 e (mem_insert_self e _)
    · exact hq.2.1 e (mem_insert_of_mem (mem_erase.mpr ⟨hex, heR⟩))
  · intro e heB
    by_cases hey : e = y
    · subst hey
      obtain ⟨h1, h2⟩ := hq_border e (mem_inter.mp hy).2
      rw [← h1, ← h2]
      exact hq.2.1 e (mem_insert_self e _)
    · exact hq.2.2.1 e (mem_insert_of_mem (mem_erase.mpr ⟨hey, heB⟩))

#print axioms merge_follows


/-!
# Edge color choice

At each vertex in `V ∖ K`, put two edges in each of two disjoint sets.
The proof selects two of these sets with the minimum number of pairs of maps that follow them.
If a pair of maps has different values at a vertex, an edge exchange decreases this number.
Thus the two maps in each pair are equal at all vertices, and the first map has the same value at all vertices.
-/

/-- Select two edge sets that force the first map to be constant. -/
theorem choose_pairs (K : Finset V) (A : Finset E)
    (hA : A ⊆ inside g K)
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (h4 : ∀ v ∉ K, (border g {v}).card = 4)
    (he : EvenState g ((inside g K)ᶜ ∪ A))
    (hc : Connected g ((inside g K)ᶜ ∪ A)) :
    ∃ R B : Finset E, Disjoint R (inside g K) ∧ Disjoint B (inside g K) ∧ Disjoint R B ∧
    R ∪ B = (inside g K)ᶜ ∧ (∀ u ∉ K, (R ∩ border g {u}).card = 2) ∧
    (∀ u ∉ K, (B ∩ border g {u}).card = 2) ∧
    ∀ p : (V → ZMod 2) × (V → ZMod 2), follows g K R B A p → ∀ u v, p.1 u = p.1 v := by
  classical
  let valid (q : Finset E × Finset E) : Prop :=
    Disjoint q.1 (inside g K) ∧ Disjoint q.2 (inside g K) ∧ Disjoint q.1 q.2 ∧
    q.1 ∪ q.2 = (inside g K)ᶜ ∧
    (∀ u ∉ K, (q.1 ∩ border g {u}).card = 2) ∧
    (∀ u ∉ K, (q.2 ∩ border g {u}).card = 2)
  let S : Finset (Finset E × Finset E) := univ.filter valid
  have hS : S.Nonempty := by
    obtain ⟨R₀, B₀, hRF, hBF, hRB, huniv, hR, hB⟩ :=
      select_ports K (inside g K) (fun _ => mem_inside) hi h4
    have hU : R₀ ∪ B₀ = (inside g K)ᶜ := by
      ext e
      have hmem : e ∈ R₀ ∪ B₀ ∪ inside g K := huniv ▸ mem_univ e
      simp only [mem_union, mem_compl] at hmem ⊢
      exact ⟨fun h hI => h.elim (disjoint_left.mp hRF · hI) (disjoint_left.mp hBF · hI),
        fun hI => hmem.resolve_right hI⟩
    exact ⟨(R₀, B₀), mem_filter.mpr ⟨mem_univ _, hRF, hBF, hRB, hU, hR, hB⟩⟩
  let score (q : Finset E × Finset E) : ℕ :=
    (univ.filter (follows g K q.1 q.2 A)).card
  obtain ⟨⟨R, B⟩, hmem, hmin⟩ := S.exists_min_image score hS
  obtain ⟨hRF, hBF, hRB, hU, hR, hB⟩ := (mem_filter.mp hmem).2
  refine ⟨R, B, hRF, hBF, hRB, hU, hR, hB, fun p hp => ?_⟩
  have heq : ∀ v, p.1 v = p.2 v := by
    intro v
    by_contra hd
    have hv : v ∉ K := fun hvK => hd (hp.1 v hvK)
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [hR v hv]; decide : 0 < (R ∩ border g {v}).card)
    obtain ⟨y, hy⟩ := card_pos.mp (by rw [hB v hv]; decide : 0 < (B ∩ border g {v}).card)
    obtain ⟨hU', hRB', hRF', hBF', hR', hB'⟩ :=
      exchange_ports K R B hi hR hB hRB hRF hBF x y v hv hx hy
    let R' := insert y (R.erase x)
    let B' := insert x (B.erase y)
    have hmem' : (R', B') ∈ S :=
      mem_filter.mpr ⟨mem_univ _, hRF', hBF', hRB', hU'.trans hU, hR', hB'⟩
    have hmerge : ∀ q, follows g K R' B' A q → follows g K R B A q ∧ q.1 v = q.2 v := fun q hq =>
      merge_follows K R B A hi hR hRB (hRF.mono_right hA) (hBF.mono_right hA) hA
        (hU.symm ▸ he) x y v hv hx hy p q hp hd hq
    have hss : univ.filter (follows g K R' B' A) ⊂ univ.filter (follows g K R B A) := by
      rw [ssubset_iff_of_subset]
      · exact ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩,
          fun h => hd (hmerge p (mem_filter.mp h).2).2⟩
      · intro q hq
        exact mem_filter.mpr ⟨mem_univ _, (hmerge q (mem_filter.mp hq).2).1⟩
    exact (card_lt_card hss).not_le (hmin (R', B') hmem')
  intro u v
  have hf : ∀ e ∈ (inside g K)ᶜ ∪ A,
      decide (p.1 (g e).1 = p.1 u) = decide (p.1 (g e).2 = p.1 u) := by
    intro e heE
    rw [← hU, mem_union, mem_union] at heE
    have hpe : p.1 (g e).1 = p.1 (g e).2 := by
      rcases heE with (heR | heB) | heA
      · exact hp.2.1 e heR
      · rw [heq, heq]
        exact hp.2.2.1 e heB
      · exact hp.2.2.2 e heA
    rw [hpe]
  have huv := hc (fun w => decide (p.1 w = p.1 u)) hf u v
  simp only [decide_true, true_eq_decide_iff] at huv
  exact huv.symm

#print axioms choose_pairs


/-!
# Saturated ports on a core cut

Each subset of `K` that is not empty and not equal to `K` has an edge of `A` in its cut.
If no edge of `A` is in the cut, the two indicator maps agree on `K` and obey the edge conditions.
The first map then has value `1` and value `0` on `K`.
This is not possible because the map is constant.
-/

omit [Fintype V] [DecidableEq E] in
/-- Show that `A` has an edge in the cut of `U`. -/
theorem saturated_ports (K : Finset V) (R B A : Finset E)
    (ha : A ⊆ inside g K)
    (hjoin : ∀ p : (V → ZMod 2) × (V → ZMod 2), follows g K R B A p → ∀ u v, p.1 u = p.1 v)
    (f : Fin 3 → V → V)
    (h0 : ∀ e ∈ R, f 0 (g e).1 = f 0 (g e).2)
    (h1 : ∀ e ∈ B, f 1 (g e).1 = f 1 (g e).2)
    (U : Finset V) (hn : U.Nonempty) (hu : U ⊂ K)
    (hu0 : ∀ x ∈ U, ∀ y ∈ K, f 0 x = f 0 y → y ∈ U)
    (hu1 : ∀ x ∈ U, ∀ y ∈ K, f 1 x = f 1 y → y ∈ U) :
    ¬ Disjoint A (border g U) := by
  intro hdisj
  have hχ (φ : V → V) (hφ : ∀ x ∈ U, ∀ y ∈ K, φ x = φ y → y ∈ U) :
      ∀ v ∈ K, (if φ v ∈ U.image φ then (1 : ZMod 2) else 0) = if v ∈ U then 1 else 0 := by
    intro v hvK
    refine if_congr ⟨fun h => ?_, mem_image_of_mem φ⟩ rfl rfl
    obtain ⟨x, hxU, hfx⟩ := mem_image.mp h
    exact hφ x hxU v hvK hfx
  let p : (V → ZMod 2) × (V → ZMod 2) :=
    (fun v => if f 0 v ∈ U.image (f 0) then 1 else 0,
     fun v => if f 1 v ∈ U.image (f 1) then 1 else 0)
  have hχ0 : ∀ v ∈ K, p.1 v = if v ∈ U then 1 else 0 := hχ (f 0) hu0
  have hχ1 : ∀ v ∈ K, p.2 v = if v ∈ U then 1 else 0 := hχ (f 1) hu1
  have hp : follows g K R B A p := by
    refine ⟨fun v hvK => (hχ0 v hvK).trans (hχ1 v hvK).symm,
      fun e heR => by simp [p, h0 e heR],
      fun e heB => by simp [p, h1 e heB],
      fun e heA => ?_⟩
    obtain ⟨h1K, h2K⟩ := mem_inside.mp (ha heA)
    have hnb : e ∉ border g U := disjoint_left.mp hdisj heA
    have hiff : (g e).1 ∈ U ↔ (g e).2 ∈ U := not_not.mp (mt mem_border.mpr hnb)
    rw [hχ0 _ h1K, hχ0 _ h2K]
    exact if_congr hiff rfl rfl
  obtain ⟨u, huU⟩ := hn
  obtain ⟨v, hvK, hvU⟩ := exists_of_ssubset hu
  have hconst := hjoin p hp u v
  rw [hχ0 u (hu.subset huU), hχ0 v hvK, if_pos huU, if_neg hvU] at hconst
  exact one_ne_zero hconst

#print axioms saturated_ports


end
end RailBridge.Uniform
