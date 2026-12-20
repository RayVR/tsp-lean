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

/-- Add edges from `(inside g K)ᶜ` to `R` until each vertex in `V ∖ K` has two cut edges in `R'`. -/
theorem star_load (K : Finset V) (R B : Finset E) (hdis : Disjoint R B)
    (hs : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (h4 : ∀ v ∉ K, (border g {v}).card = 4)
    (hr : ∀ v ∉ K, (R ∩ border g {v}).card ≤ 2)
    (hb : ∀ v ∉ K, (B ∩ border g {v}).card ≤ 2) :
    ∃ R' : Finset E, R ⊆ R' ∧ R' ⊆ R ∪ (inside g K)ᶜ ∧ Disjoint R' B ∧
       ∀ v ∉ K, (R' ∩ border g {v}).card = 2 := by
  have hex : ∀ v : V, ∃ S : Finset E,
      v ∉ K → S ⊆ border g {v} \ (R ∪ B) ∧ S.card = 2 - (R ∩ border g {v}).card := by
    intro v
    by_cases hv : v ∉ K
    · have hcard : 2 - (R ∩ border g {v}).card ≤ (border g {v} \ (R ∪ B)).card := by
        have hsum := card_sdiff_add_card_inter (border g {v}) (R ∪ B)
        have hunion : (border g {v} ∩ (R ∪ B)).card ≤
            (R ∩ border g {v}).card + (B ∩ border g {v}).card := by
          rw [inter_union_distrib_left, inter_comm (border g {v}) R, inter_comm (border g {v}) B]
          exact card_union_le _ _
        have := h4 v hv
        have := hr v hv
        have := hb v hv
        omega
      obtain ⟨S, hS, hc⟩ := exists_subset_card_eq hcard
      exact ⟨S, fun _ => ⟨hS, hc⟩⟩
    · exact ⟨∅, fun h => (hv h).elim⟩
  choose T hT using hex
  let R' : Finset E := R ∪ Kᶜ.biUnion T
  refine ⟨R', subset_union_left, ?_, ?_, ?_⟩
  · refine union_subset subset_union_left ?_
    refine (biUnion_subset.mpr fun v hv => ?_).trans subset_union_right
    exact (hT v (mem_compl.mp hv)).1.trans
      (sdiff_subset.trans fun _ he => mem_compl.mpr (disjoint_left.mp
        (disjoint_border_core (fun _ => mem_inside) (mem_compl.mp hv)) he))
  · refine disjoint_union_left.mpr ⟨hdis, (disjoint_biUnion_left Kᶜ T B).mpr fun v hv => ?_⟩
    exact (disjoint_sdiff_self_left.mono_left (hT v (mem_compl.mp hv)).1).mono_right
      subset_union_right
  · intro v hv
    have hTint : Kᶜ.biUnion T ∩ border g {v} = T v := by
      ext e
      simp only [mem_inter, mem_biUnion, mem_compl]
      constructor
      · rintro ⟨⟨u, hu, heu⟩, hev⟩
        have huv : u = v :=
          eq_of_mem_border_outside hs hu hv (sdiff_subset ((hT u hu).1 heu)) hev
        exact huv ▸ heu
      · intro hev
        exact ⟨⟨v, hv, hev⟩, sdiff_subset ((hT v hv).1 hev)⟩
    have hdisRT : Disjoint (R ∩ border g {v}) (T v) :=
      ((disjoint_sdiff_self_left.mono_left (hT v hv).1).mono_right
        subset_union_left).symm.mono_left inter_subset_left
    rw [union_inter_distrib_right, hTint, card_union_of_disjoint hdisRT, (hT v hv).2]
    have := hr v hv
    omega

#print axioms star_load

/-- Give each vertex in `V ∖ K` two edges of each color. -/
theorem select_ports (K : Finset V) (F : Finset E)
    (hF : ∀ e, e ∈ F ↔ (g e).1 ∈ K ∧ (g e).2 ∈ K)
    (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (h4 : ∀ v ∉ K, (border g {v}).card = 4) :
    ∃ R B : Finset E, Disjoint R F ∧ Disjoint B F ∧ Disjoint R B ∧
      R ∪ B ∪ F = univ ∧ (∀ v ∉ K, (R ∩ border g {v}).card = 2) ∧
      (∀ v ∉ K, (B ∩ border g {v}).card = 2) := by
  obtain ⟨R, -, h, -, hr⟩ :=
    star_load K ∅ ∅ (by simp) hi h4 (by simp) (by simp)
  have hF' : F = inside g K := by ext e; exact (hF e).trans mem_inside.symm
  have hRF : Disjoint R F := by
    rw [hF']
    exact disjoint_compl_left.mono_left (by simpa only [empty_union] using h)
  let B := (R ∪ F)ᶜ
  have hBF : Disjoint B F := disjoint_compl_left.mono_right subset_union_right
  have hRB : Disjoint R B := disjoint_compl_right.mono_left subset_union_left
  have huniv : R ∪ B ∪ F = univ := by
    rw [union_right_comm]
    exact sup_compl_eq_top
  refine ⟨R, B, hRF, hBF, hRB, huniv, hr, fun v hv => ?_⟩
  have hdis := disjoint_border_core hF hv
  have heq : B ∩ border g {v} = border g {v} \ R := by
    ext e
    simp only [B, mem_inter, mem_compl, mem_union, mem_sdiff, not_or]
    exact ⟨fun he => ⟨he.2, he.1.1⟩, fun he => ⟨⟨he.2, disjoint_left.mp hdis he.1⟩, he.1⟩⟩
  rw [heq]
  have hsum := card_sdiff_add_card_inter (border g {v}) R
  rw [inter_comm, hr v hv, h4 v hv] at hsum
  omega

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

theorem incidence_sum (g : E → V × V) (X : Finset E) (f : E → V → ZMod 2) :
    (∑ e ∈ X, (f e (g e).1 + f e (g e).2)) =
      ∑ v, ∑ e ∈ X ∩ border g {v}, f e v := by
  simp_rw [← filter_mem_eq_inter, sum_filter]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun e _ => ?_
  by_cases hx : (g e).1 = (g e).2
  · simp [mem_border, hx, zmod_two_double]
  have ht (v : V) : (if e ∈ border g {v} then f e v else 0) =
      (if (g e).1 = v then f e (g e).1 else 0) +
      (if (g e).2 = v then f e (g e).2 else 0) := by
    by_cases hu : (g e).1 = v
    · subst v
      simp [mem_border, Ne.symm hx]
    by_cases hv : (g e).2 = v
    · subst v
      simp [mem_border, hx]
    simp [mem_border, hu, hv]
  simp_rw [ht]
  rw [sum_add_distrib]
  simp

/-- Each function that is zero on the core gives zero edge sum on `R`. -/
theorem port_parity (K : Finset V) (R : Finset E)
    (hr : ∀ v ∉ K, (R ∩ border g {v}).card = 2) :
    ∀ f : V → ZMod 2, (∀ v ∈ K, f v = 0) →
      (∑ e ∈ R, (f (g e).1 + f (g e).2)) = 0 := by
  intro f hf
  rw [incidence_sum g R (fun _ v => f v)]
  refine sum_eq_zero fun v _ => ?_
  by_cases hv : v ∈ K
  · simp [hf v hv]
  · rw [sum_const, hr v hv, two_smul, zmod_two_double]

#print axioms port_attachment
#print axioms port_parity
#print axioms incidence_sum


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
    (port_attachment K F B hi hB hf) hRF hBF hRB hE he (port_parity K R hR) h5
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
theorem spare_completion [Nontrivial V] (r : V)
    (hc : Connected g X) (he : EvenState g X) (K : Finset V)
    (h4 : ∀ v ∉ K, (border g {v}).card = 4 ∧ border g {v} ⊆ X)
    (hsplit : let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
      EvenState h univ →
      (∀ v ∉ K, (border h {v}).card = 4) →
      ∃ Y, Connected h Y ∧ EvenState h Y ∧ Connected h Yᶜ ∧ EvenState h Yᶜ) :
    ∃ L : Fin 3 → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 2 * ∑ e, c (g e).1 (g e).2 := by
  let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
  obtain ⟨hp, hs⟩ := spare_copies he
  have hd (v : V) (hv : v ∉ K) : (border h {v}).card = 4 := by
    obtain ⟨hdeg, hx⟩ := h4 v hv
    have hcard := hs {v}
    rw [inter_eq_right.mpr hx, hdeg] at hcard
    change (border h {v}).card + 4 = 2 * 4 at hcard
    omega
  obtain ⟨Y, hy, py, hz, pz⟩ := hsplit hp hd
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
  refine spare_completion r hc he K h4 ?_
  intro h hp hd
  have hI (e) : (h e).1 ∈ K ∨ (h e).2 ∈ K := by
    cases e with
    | inl e => exact hi e
    | inr e => exact hi e.val
  refine split_independent K hne hp hI hd fun U hn hu => ?_
  have hs : (inside h K ∩ border h U).card + (X ∩ (inside g K ∩ border g U)).card =
      2 * (inside g K ∩ border g U).card := spare_inside K U
  exact Nat.le_of_add_le_add_right ((h5 U hn hu).trans_eq hs.symm)

#print axioms spare_completion
#print axioms split_independent
#print axioms independent_first_walk


end
end RailBridge.Uniform
