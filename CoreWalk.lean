import CoreColor
import SpareWalk

/-!
# Edge partition at independent vertices

Each edge has a minimum of one endpoint in `K`.
Each vertex in `V ∖ K` has four edges in its cut.
Select two of these edges for each color.
Independence makes the choices at different vertices compatible.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X : Finset E}

omit [Fintype V] [DecidableEq E] in
private lemma disjoint_border_core {K : Finset V} {F : Finset E}
    (hF : ∀ e, e ∈ F ↔ (g e).1 ∈ K ∧ (g e).2 ∈ K) {v : V} (hv : v ∉ K) :
    Disjoint (border g {v}) F := by
  rw [disjoint_left]
  intro e heb heF
  have h12 := (hF e).mp heF
  simp only [mem_border, mem_singleton] at heb
  have h1 : (g e).1 ≠ v := fun h => hv (h ▸ h12.1)
  have h2 : (g e).2 ≠ v := fun h => hv (h ▸ h12.2)
  exact heb (iff_of_false h1 h2)

omit [Fintype V] [DecidableEq E] in
private lemma eq_of_mem_border_outside {K : Finset V}
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    {u v : V} (hu : u ∉ K) (hv : v ∉ K) {e : E}
    (heu : e ∈ border g {u}) (hev : e ∈ border g {v}) :
    u = v := by
  simp only [mem_border, mem_singleton] at heu hev
  rcases hi e with h1 | h2
  · have h1u : (g e).1 ≠ u := fun h => hu (h ▸ h1)
    have h1v : (g e).1 ≠ v := fun h => hv (h ▸ h1)
    have h2u : (g e).2 = u := by_contra fun h => heu (iff_of_false h1u h)
    have h2v : (g e).2 = v := by_contra fun h => hev (iff_of_false h1v h)
    exact h2u.symm.trans h2v
  · have h2u : (g e).2 ≠ u := fun h => hu (h ▸ h2)
    have h2v : (g e).2 ≠ v := fun h => hv (h ▸ h2)
    have h1u : (g e).1 = u := by_contra fun h => heu (iff_of_false h h2u)
    have h1v : (g e).1 = v := by_contra fun h => hev (iff_of_false h h2v)
    exact h1u.symm.trans h1v

/-- Give each vertex in `V ∖ K` two edges of each color. -/
theorem select_ports (K : Finset V) (F : Finset E)
    (hF : ∀ e, e ∈ F ↔ (g e).1 ∈ K ∧ (g e).2 ∈ K)
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (h4 : ∀ v ∉ K, (border g {v}).card = 4) :
    ∃ R B : Finset E, Disjoint R F ∧ Disjoint B F ∧ Disjoint R B ∧
      R ∪ B ∪ F = univ ∧ (∀ v ∉ K, (R ∩ border g {v}).card = 2) ∧
      (∀ v ∉ K, (B ∩ border g {v}).card = 2) := by
  have hex : ∀ v : V, ∃ S : Finset E, v ∉ K → S ⊆ border g {v} ∧ S.card = 2 := by
    intro v
    by_cases hv : v ∉ K
    · obtain ⟨S, hS, hc⟩ := exists_subset_card_eq
        (show 2 ≤ (border g {v}).card by rw [h4 v hv]; decide)
      exact ⟨S, fun _ => ⟨hS, hc⟩⟩
    · exact ⟨∅, fun h => (hv h).elim⟩
  choose P hP using hex
  let R : Finset E := Kᶜ.biUnion P
  let B : Finset E := (R ∪ F)ᶜ
  have hRF : Disjoint R F :=
    (disjoint_biUnion_left Kᶜ P F).mpr fun v hv =>
      (disjoint_border_core hF (mem_compl.mp hv)).mono_left (hP v (mem_compl.mp hv)).1
  have hBF : Disjoint B F := disjoint_compl_left.mono_right subset_union_right
  have hRB : Disjoint R B := disjoint_compl_right.mono_left subset_union_left
  have huniv : R ∪ B ∪ F = univ := by
    rw [union_right_comm]
    exact sup_compl_eq_top
  have hRint : ∀ v ∉ K, R ∩ border g {v} = P v := by
    intro v hv
    ext e
    simp only [R, mem_inter, mem_biUnion, mem_compl]
    constructor
    · rintro ⟨⟨u, hu, heu⟩, hev⟩
      have huv : u = v := eq_of_mem_border_outside hi hu hv ((hP u hu).1 heu) hev
      exact huv ▸ heu
    · intro hev
      exact ⟨⟨v, hv, hev⟩, (hP v hv).1 hev⟩
  have hBint : ∀ v ∉ K, B ∩ border g {v} = border g {v} \ P v := by
    intro v hv
    ext e
    simp only [B, mem_inter, mem_compl, mem_union, mem_sdiff, not_or]
    constructor
    · rintro ⟨⟨heR, _⟩, heb⟩
      exact ⟨heb, fun heP => heR (mem_inter.mp (hRint v hv ▸ heP)).1⟩
    · rintro ⟨heb, heP⟩
      refine ⟨⟨fun heR => heP (hRint v hv ▸ mem_inter.mpr ⟨heR, heb⟩), ?_⟩, heb⟩
      exact disjoint_left.mp (disjoint_border_core hF hv) heb
  refine ⟨R, B, hRF, hBF, hRB, huniv, ?_, ?_⟩
  · intro v hv
    rw [hRint v hv]
    exact (hP v hv).2
  · intro v hv
    rw [hBint v hv, card_sdiff (hP v hv).1, h4 v hv, (hP v hv).2]

#print axioms select_ports


/-!
# Local attachment and parity for a core vertex set

Each edge has one or two endpoints in `K`.
Each vertex in `V ∖ K` has two cut edges in `R`.
If `F` connects `K`, then `R ∪ F` connects all vertices.
For each `ZMod 2` function that is zero on `K`, the edge sum on `R` is zero.
-/

omit [Fintype V] in
/-- Show that `R ∪ F` connects all vertices when `F` connects `K`. -/
theorem port_attachment (K : Finset V) (F R : Finset E)
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (hr : ∀ v ∉ K, (R ∩ border g {v}).card = 2)
    (hfree : ∀ f : V → Bool, (∀ e ∈ F, f (g e).1 = f (g e).2) →
      ∀ u ∈ K, ∀ v ∈ K, f u = f v) : Connected g (R ∪ F) := by
  intro f hf u v
  have hcore : ∀ x : V, ∃ k ∈ K, f x = f k := by
    intro x
    by_cases hx : x ∈ K
    · exact ⟨x, hx, rfl⟩
    · obtain ⟨e, he⟩ := card_pos.mp (by rw [hr x hx]; decide : 0 < (R ∩ border g {x}).card)
      obtain ⟨heR, heb⟩ := mem_inter.mp he
      have hfe : f (g e).1 = f (g e).2 := hf e (mem_union_left F heR)
      rw [mem_border, mem_singleton, mem_singleton] at heb
      rcases hi e with h1 | h2
      · have hne : (g e).1 ≠ x := fun h => hx (h ▸ h1)
        have h2x : (g e).2 = x := by tauto
        exact ⟨(g e).1, h1, h2x ▸ hfe.symm⟩
      · have hne : (g e).2 ≠ x := fun h => hx (h ▸ h2)
        have h1x : (g e).1 = x := by tauto
        exact ⟨(g e).2, h2, h1x ▸ hfe⟩
  obtain ⟨ku, hku, hfu⟩ := hcore u
  obtain ⟨kv, hkv, hfv⟩ := hcore v
  exact hfu.trans ((hfree f (fun e he => hf e (mem_union_right R he)) ku hku kv hkv).trans hfv.symm)

omit [Fintype V] in
/-- Show that the edge sum on `R` is zero for each function that is zero on `K`. -/
theorem port_parity (K : Finset V) (R : Finset E)
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (hr : ∀ v ∉ K, (R ∩ border g {v}).card = 2) :
    ∀ f : V → ZMod 2, (∀ v ∈ K, f v = 0) →
      (∑ e ∈ R, (f (g e).1 + f (g e).2)) = 0 := by
  intro f hf
  let S : Finset V := (R.biUnion fun e => {(g e).1, (g e).2}) \ K
  have hterm : ∀ e ∈ R,
      f (g e).1 + f (g e).2 = ∑ v ∈ S, if e ∈ border g {v} then f v else 0 := by
    intro e heR
    rcases hi e with h1 | h2
    · rw [hf _ h1, zero_add]
      have hiff : ∀ v ∈ S, e ∈ border g {v} ↔ (g e).2 = v := fun v hv => by
        have hne : (g e).1 ≠ v := fun h => (mem_sdiff.mp hv).2 (h ▸ h1)
        simp [hne]
      rw [sum_congr rfl fun v hv => if_congr (hiff v hv) rfl rfl, sum_ite_eq]
      by_cases h2 : (g e).2 ∈ K
      · rw [if_neg fun h => (mem_sdiff.mp h).2 h2, hf _ h2]
      · rw [if_pos (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e, heR, by simp⟩, h2⟩)]
    · rw [hf _ h2, add_zero]
      have hiff : ∀ v ∈ S, e ∈ border g {v} ↔ (g e).1 = v := fun v hv => by
        have hne : (g e).2 ≠ v := fun h => (mem_sdiff.mp hv).2 (h ▸ h2)
        simp [hne]
      rw [sum_congr rfl fun v hv => if_congr (hiff v hv) rfl rfl, sum_ite_eq]
      by_cases h1 : (g e).1 ∈ K
      · rw [if_neg fun h => (mem_sdiff.mp h).2 h1, hf _ h1]
      · rw [if_pos (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e, heR, by simp⟩, h1⟩)]
  calc
    (∑ e ∈ R, (f (g e).1 + f (g e).2))
      = ∑ e ∈ R, ∑ v ∈ S, if e ∈ border g {v} then f v else 0 := sum_congr rfl hterm
    _ = ∑ v ∈ S, ∑ e ∈ R, if e ∈ border g {v} then f v else 0 := sum_comm
    _ = 0 := sum_eq_zero fun v hv => by
      have hvK : v ∉ K := (mem_sdiff.mp hv).2
      rw [← sum_filter, filter_mem_eq_inter, sum_const, hr v hvK, two_smul, zmod_two_double]

#print axioms port_attachment
#print axioms port_parity


/-!
# Three tours with an independent set of vertices of degree four

At each such vertex, select two edges of each color.
Each cut of the other vertices must have five or more free edges between its two sides.
-/

/-- Divide an even graph into two connected even graphs.
The vertices in `V ∖ K` have degree four and are independent. -/
theorem split_independent (K : Finset V) (hne : K.Nonempty)
    (he : EvenState g univ)
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (h4 : ∀ v ∉ K, (border g {v}).card = 4)
    (h5 : ∀ U : Finset V, U.Nonempty → U ⊂ K → 5 ≤ (inside g K ∩ border g U).card) :
    ∃ X : Finset E, Connected g X ∧ EvenState g X ∧ Connected g Xᶜ ∧ EvenState g Xᶜ := by
  obtain ⟨r, hr⟩ := hne
  let F := inside g K
  obtain ⟨R, B, hRF, hBF, hRB, hE, hR, hB⟩ := select_ports K F (fun _ => mem_inside) hi h4
  have hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K := fun _ h => mem_inside.mp h
  have hf := core_constant K F hs fun U hn hu =>
    lt_of_lt_of_le (by decide : 0 < 5) (h5 U hn hu)
  obtain ⟨X, -, -, hx⟩ := core_extension K F R B r hr hs (port_attachment K F R hi hR hf)
    (port_attachment K F B hi hB hf) hRF hBF hRB hE he (port_parity K R hi hR) h5
  exact ⟨X, hx⟩

omit [Fintype V] in
theorem spare_inside (K U : Finset V) :
    let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
    (inside h K ∩ border h U).card + (X ∩ (inside g K ∩ border g U)).card =
      2 * (inside g K ∩ border g U).card := by
  intro h
  let q (p : V × V) : ℕ := if p.1 ∈ K ∧ p.2 ∈ K ∧ ¬ (p.1 ∈ U ↔ p.2 ∈ U) then 1 else 0
  have hcount {A : Type} [Fintype A] [DecidableEq A] (d : A → V × V) (Y : Finset A) :
      (Y ∩ (inside d K ∩ border d U)).card = ∑ e ∈ Y, q (d e) := by
    rw [← filter_mem_eq_inter, card_filter]
    simp only [mem_inter, mem_inside, mem_border, and_assoc, q]
  have hall {A : Type} [Fintype A] [DecidableEq A] (d : A → V × V) :
      (inside d K ∩ border d U).card = ∑ e, q (d e) := by
    simpa only [univ_inter] using hcount d univ
  rw [hall, hcount, hall, two_mul]
  exact sum_spare q

#print axioms spare_inside

/-- After the first walk, use two connected even colors on the spare copies. -/
theorem independent_completion [Nontrivial V] (r : V)
    (hc : Connected g X) (he : EvenState g X) (K : Finset V)
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (h4 : ∀ v ∉ K, (border g {v}).card = 4 ∧ border g {v} ⊆ X)
    (hsplit : let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
      EvenState h univ → (∀ e, (h e).1 ∈ K ∨ (h e).2 ∈ K) →
      (∀ v ∉ K, (border h {v}).card = 4) →
      ∃ Y, Connected h Y ∧ EvenState h Y ∧ Connected h Yᶜ ∧ EvenState h Yᶜ) :
    ∃ L : Fin 3 → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 2 * ∑ e, c (g e).1 (g e).2 := by
  let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
  obtain ⟨hp, hs⟩ := spare_copies he
  have hI (e) : (h e).1 ∈ K ∨ (h e).2 ∈ K := by
    cases e with
    | inl e => exact hi e
    | inr e => exact hi e.val
  have hd (v : V) (hv : v ∉ K) : (border h {v}).card = 4 := by
    obtain ⟨hdeg, hx⟩ := h4 v hv
    have hcard := hs {v}
    rw [inter_eq_right.mpr hx, hdeg] at hcard
    change (border h {v}).card + 4 = 2 * 4 at hcard
    omega
  obtain ⟨Y, hy, py, hz, pz⟩ := hsplit hp hI hd
  obtain ⟨l, hl, pl⟩ := even_connected_tour r py hy
  obtain ⟨k, hk, pk⟩ := even_connected_tour r pz hz
  refine complete_first_walk r hc he ⟨fun b => if b then l else k, ?_, fun c cs cz ct => ?_⟩
  · intro b
    cases b <;> assumption
  · rw [Fintype.sum_bool, ← sum_add_sum_compl Y (fun e => c (h e).1 (h e).2)]
    exact add_le_add (pl c cs cz ct) (pk c cs cz ct)

/-- The number of independent vertices with two visits has no fixed limit.
Count two copies of each core edge. Subtract the copies that the first walk uses. -/
theorem independent_first_walk [Nontrivial V] (r : V)
    (hc : Connected g X) (he : EvenState g X) (K : Finset V) (hne : K.Nonempty)
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (h4 : ∀ v ∉ K, (border g {v}).card = 4 ∧ border g {v} ⊆ X)
    (h5 : ∀ U : Finset V, U.Nonempty → U ⊂ K →
      5 + (X ∩ (inside g K ∩ border g U)).card ≤ 2 * (inside g K ∩ border g U).card) :
    ∃ L : Fin 3 → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 2 * ∑ e, c (g e).1 (g e).2 := by
  refine independent_completion r hc he K hi h4 ?_
  intro h hp hI hd
  refine split_independent K hne hp hI hd fun U hn hu => ?_
  have hs : (inside h K ∩ border h U).card + (X ∩ (inside g K ∩ border g U)).card =
      2 * (inside g K ∩ border g U).card := spare_inside K U
  exact Nat.le_of_add_le_add_right ((h5 U hn hu).trans_eq hs.symm)

#print axioms independent_completion
#print axioms split_independent
#print axioms independent_first_walk


end
end RailBridge.Uniform
