import SpareCover

/-!
# Six tours from four even connected complements

Each even connected complement `(B i)ᶜ` gives one tour.
The four edge sets `B i` make one even graph.
Suppose that each nonempty proper cut has four or more edges in total.
If three vertices meet each shore of cut size four, that graph gives two more tours.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private lemma sum_leftover_edges {M : Type} [AddCommMonoid M] (B : Fin 4 → Finset E)
    (φ : V × V → M) :
    (∑ e : (Σ i : Fin 4, ↥(B i)), φ (g e.2.val)) = ∑ i : Fin 4, ∑ e ∈ B i, φ (g e) := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => sum_coe_sort (B i) (fun e => φ (g e))

omit [Fintype V] [DecidableEq V] in
private lemma sum_leftover_add_compl {M : Type} [AddCommMonoid M] (B : Fin 4 → Finset E)
    (φ : V × V → M) :
    (∑ e : (Σ i : Fin 4, ↥(B i)), φ (g e.2.val)) + ∑ i : Fin 4, ∑ e ∈ (B i)ᶜ, φ (g e) =
      4 • ∑ e, φ (g e) := by
  rw [sum_leftover_edges, ← sum_add_distrib]
  simp_rw [sum_add_sum_compl, sum_const, card_univ, Fintype.card_fin]

/-- Give six tours from four even connected complements when three vertices meet each shore of cut size four. -/
theorem four_complements [Nontrivial V] (r : V) (B : Fin 4 → Finset E)
    (he : ∀ i, EvenState g (B i)ᶜ) (hc : ∀ i, Connected g (B i)ᶜ)
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ univ →
      4 ≤ ∑ i, (B i ∩ border g U).card)
    (T : Finset V) (ht : T.card ≤ 3)
    (hit : ∀ U : Finset V, (∑ i, (B i ∩ border g U).card) = 4 → ∃ v ∈ U, v ∈ T) :
    ∃ L : Fin 4 ⊕ Bool → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 4 * ∑ e, c (g e).1 (g e).2 := by
  let h : (Σ i : Fin 4, ↥(B i)) → V × V := fun e => g e.2.val
  have heven : EvenState h univ := fun f => by
    have hsum := sum_leftover_add_compl (g := g) B (fun p => f p.1 + f p.2)
    have h0 : (∑ i : Fin 4, ∑ e ∈ (B i)ᶜ, (f (g e).1 + f (g e).2)) = 0 :=
      sum_eq_zero fun i _ => he i f
    rw [h0, add_zero, nsmul_eq_mul, Nat.cast_ofNat, show (4 : ZMod 2) = 0 by decide, zero_mul] at hsum
    exact hsum
  have hborder (U : Finset V) :
      (border h U).card = ∑ i, (B i ∩ border g U).card := by
    let ind : V × V → ℕ := fun p => if ¬ (p.1 ∈ U ↔ p.2 ∈ U) then 1 else 0
    have hcard : (border h U).card = ∑ e, ind (h e) := by
      simp [border, ind, card_filter]
    have hinter (i : Fin 4) : (B i ∩ border g U).card = ∑ e ∈ B i, ind (g e) := by
      have heq : B i ∩ border g U = (B i).filter fun e => ¬ ((g e).1 ∈ U ↔ (g e).2 ∈ U) := by
        ext e
        simp [mem_border]
      rw [heq, card_filter]
    rw [hcard, sum_leftover_edges (g := g) B ind]
    exact sum_congr rfl fun i _ => (hinter i).symm
  obtain ⟨k, hk, pk⟩ := two_spare_tours (g := h) r heven
    (fun U hn hp => by rw [hborder U]; exact hcut U hn hp) T ht
    (fun U h4 => hit U (by rwa [← hborder U]))
  choose l hl pl using fun i => even_connected_tour r (he i) (hc i)
  refine ⟨Sum.elim l k, ?_, fun c cs cz ct => ?_⟩
  · intro i
    cases i with
    | inl i => exact hl i
    | inr b => exact hk b
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hsum := sum_leftover_add_compl (g := g) B (fun p => c p.1 p.2)
    have h4 : (4 : ℕ) • (∑ e, c (g e).1 (g e).2) = 4 * ∑ e, c (g e).1 (g e).2 := by
      rw [nsmul_eq_mul, Nat.cast_ofNat]
    have hle : (∑ i : Fin 4, pathCost c r (l i) r) ≤ ∑ i : Fin 4, ∑ e ∈ (B i)ᶜ, c (g e).1 (g e).2 :=
      sum_le_sum fun i _ => pl i c cs cz ct
    linarith [hsum, h4, hle, pk c cs cz ct]

#print axioms four_complements

end
end RailBridge.Uniform

/-!
# Four even sets with connected pairs

The union of each pair of different sets is connected.
Thus at most one set has no edge in a given nonempty proper cut.
Each other set has two or more edges in that cut.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

omit [Fintype V] in
theorem even_inter_border {S : Finset E} (he : EvenState g S) (U : Finset V) :
    Even (S ∩ border g U).card := by
  have he' : EvenState (fun e : ↥S => g e.val) univ := fun f => by
    rw [sum_coe_sort S (fun e => f (g e).1 + f (g e).2)]
    exact he f
  have hcard : (border (fun e : ↥S => g e.val) U).card = (S ∩ border g U).card := by
    refine card_bij (fun e _ => e.val) ?_ ?_ ?_
    · intro e he
      exact mem_inter.mpr ⟨e.2, by simpa [mem_border] using he⟩
    · intro e₁ _ e₂ _ h
      exact Subtype.ext h
    · intro e he
      rcases mem_inter.mp he with ⟨hS, hB⟩
      exact ⟨⟨e, hS⟩, by simpa [mem_border] using hB, rfl⟩
  rw [← hcard]
  exact even_border he' U

/-- A connected set crosses each nonempty proper cut. -/
theorem connected_border_pos {S : Finset E} (hc : Connected g S)
    (U : Finset V) (hn : U.Nonempty) (hu : U ≠ univ) :
    0 < (S ∩ border g U).card := by
  by_contra h
  have hempty : S ∩ border g U = ∅ := card_eq_zero.mp (by omega)
  have hf : ∀ e ∈ S, decide ((g e).1 ∈ U) = decide ((g e).2 ∈ U) := by
    intro e he
    have hb : e ∉ border g U := fun hb => by
      have : e ∈ S ∩ border g U := mem_inter.mpr ⟨he, hb⟩
      simp [hempty] at this
    simpa [mem_border] using hb
  obtain ⟨u, huU⟩ := hn
  obtain ⟨v, hvU⟩ : ∃ v, v ∉ U := by
    by_contra hall
    push_neg at hall
    exact hu (eq_univ_iff_forall.mpr hall)
  have heq := hc (fun w => decide (w ∈ U)) hf u v
  simp [huU, hvU] at heq

/-- Each nonempty proper cut has a total size of six or more. -/
theorem pair_cut (B : Fin 4 → Finset E) (he : ∀ i, EvenState g (B i))
    (hc : ∀ i j, i ≠ j → Connected g (B i ∪ B j))
    (U : Finset V) (hn : U.Nonempty) (hu : U ≠ univ) :
    6 ≤ ∑ i, (B i ∩ border g U).card := by
  rw [Fin.sum_univ_four]
  obtain ⟨k0, h0⟩ := even_inter_border (he 0) U
  obtain ⟨k1, h1⟩ := even_inter_border (he 1) U
  obtain ⟨k2, h2⟩ := even_inter_border (he 2) U
  obtain ⟨k3, h3⟩ := even_inter_border (he 3) U
  have hpair (i j : Fin 4) (hij : i ≠ j) :
      0 < (B i ∩ border g U).card + (B j ∩ border g U).card := by
    have hpos := connected_border_pos (hc i j hij) U hn hu
    rw [union_inter_distrib_right] at hpos
    exact lt_of_lt_of_le hpos (card_union_le _ _)
  have h01 := hpair 0 1 (by decide)
  have h02 := hpair 0 2 (by decide)
  have h03 := hpair 0 3 (by decide)
  have h12 := hpair 1 2 (by decide)
  have h13 := hpair 1 3 (by decide)
  have h23 := hpair 2 3 (by decide)
  omega

#print axioms pair_cut

/-- Connectivity of each pair supplies the cut condition without marks. -/
theorem pairwise_six [Nontrivial V] (r : V) (B : Fin 4 → Finset E)
    (hg : EvenState g univ)
    (he : ∀ i, EvenState g (B i)ᶜ) (hc : ∀ i, Connected g (B i)ᶜ)
    (hp : ∀ i j, i ≠ j → Connected g (B i ∪ B j)) :
    ∃ L : Fin 4 ⊕ Bool → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 4 * ∑ e, c (g e).1 (g e).2 := by
  have hB (i) : EvenState g (B i) := by
    intro f
    have h := sum_add_sum_compl (B i) (fun e => f (g e).1 + f (g e).2)
    rw [he i f, add_zero] at h
    exact h.trans (hg f)
  have h6 := pair_cut B hB hp
  refine four_complements r B he hc (fun U hn hu => le_trans (by decide) (h6 U hn hu)) ∅
    (by simp) ?_
  intro U hu
  have hn : U.Nonempty := by
    by_contra hem
    simp [not_nonempty_iff_eq_empty.mp hem, border] at hu
  have hp' : U ≠ univ := by
    rintro rfl
    simp [border] at hu
  have := h6 U hn hp'
  omega

#print axioms connected_border_pos
#print axioms even_inter_border
#print axioms pairwise_six

end
end RailBridge.Uniform
