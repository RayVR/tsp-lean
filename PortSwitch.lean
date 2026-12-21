import PortExchange

/-!
# Connected pairs of spokes

Minimize the number of Boolean functions that agree along each link.
If one such function separates the two links at a star, exchange two endpoints there.
The exchange removes this function. By parity, the exchange adds no new function.
-/

namespace RailBridge.Uniform.FourPorts

open Finset

variable {V I : Type}

private lemma separated_row {q : I → Fin 4 → V} {f : V → Bool}
    (hf : Follows q f f) (hnw : ¬ Whole q f) : ∃ i, f (q i 0) ≠ f (q i 2) := by
  by_contra! h
  apply hnw
  intro i j k
  have hval : ∀ m : Fin 4, f (q i m) = f (q i 0) := by
    intro m
    fin_cases m
    · rfl
    · exact (hf i).1.symm
    · exact (h i).symm
    · exact (hf i).2.symm.trans (h i).symm
  rw [hval j, hval k]

variable [Fintype I] [DecidableEq I]

private theorem retain_links {q : I → Fin 4 → V} (he : EvenTips q)
    {f h : V → Bool} {i : I}
    (hf : Follows q f f) (hsep : f (q i 0) ≠ f (q i 2))
    (hh : Follows (changeRow q i (Equiv.swap 1 2)) h h) : Follows q h h := by
  have hrest (k) (hk : k ≠ i) : h (q k 0) = h (q k 1) ∧ h (q k 2) = h (q k 3) := by
    simpa [hk] using hh k
  intro k
  by_cases hk : k = i
  · subst k
    have hc : h (q i 0) = h (q i 2) ∧ h (q i 1) = h (q i 3) := by
      simpa [Equiv.swap_apply_def] using hh i
    have h01 : h (q i 0) = h (q i 1) := by
      by_contra hn
      rcases pair_balance q he i h f hrest (fun j _ => hf j) hn with
        ⟨-, h0, -, -⟩ | ⟨-, h0, -, -⟩
      · exact hsep h0
      · exact hsep (h0.trans (hf i).2.symm)
    exact ⟨h01, hc.1.symm.trans (h01.trans hc.2)⟩
  · exact hrest k hk

/-- Pair the spokes without loss of connectivity. -/
theorem preserve_links [Fintype V] [DecidableEq V] (p : I → Fin 4 → V) (he : EvenTips p) :
    ∃ q, Reorders p q ∧ Preserves q := by
  classical
  let S (q : I → Fin 4 → V) : Finset (V → Bool) := univ.filter fun f => Follows q f f
  let C := univ.filter fun q => Reorders p q
  have hex : C.Nonempty := ⟨p, mem_filter.mpr ⟨mem_univ _, Reorders.refl p⟩⟩
  obtain ⟨q, hq, hmin⟩ := exists_min_image C (fun q => (S q).card) hex
  have hr : Reorders p q := (mem_filter.mp hq).2
  refine ⟨q, hr, ?_⟩
  intro f hf
  by_contra hn
  obtain ⟨i, hsep⟩ := separated_row hf hn
  let q' := changeRow q i (Equiv.swap 1 2)
  have hq' : q' ∈ C := mem_filter.mpr ⟨mem_univ _, hr.trans (change_order q i _)⟩
  refine (not_lt_of_ge (hmin q' hq')) (card_lt_card ⟨?_, ?_⟩)
  · intro h hh
    simp only [S, mem_filter, mem_univ, true_and] at hh ⊢
    exact retain_links (hr.even he) hf hsep hh
  · intro h
    have hh : Follows q' f f := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _, hf⟩))).2
    exact hsep (by simpa [q', Equiv.swap_apply_def] using (hh i).1)

#print axioms preserve_links

end RailBridge.Uniform.FourPorts

/-!
# A shore that needs more than two label functions

Interchange the colors at one star that crosses the shore.
If the shore has a representation for each choice, the difference of the red labels gives a new pairing.
The new links stay on their own sides of the shore.
-/

namespace RailBridge.Uniform.FourPorts

open Finset

variable {V I : Type}
open RailBridge.Uniform

variable [Fintype I] [DecidableEq I] {q : I → Fin 4 → V}

/-- A minimum cannot have a representation for each choice. -/
private theorem reduce_visits (he : EvenTips q) (hp : Preserves q)
    (i : I) (d s : V → ℤ)
    (hd : ∀ k, k ≠ i → d (q k 0) = d (q k 1) ∧ d (q k 2) = d (q k 3))
    (hs : ∀ v, s v = 0 ∨ s v = 1)
    (h₁ : d (q i 0) - d (q i 1) = s (q i 1) - s (q i 0))
    (h₂ : d (q i 2) - d (q i 3) = s (q i 2) - s (q i 3))
    (hc : s (q i 0) ≠ s (q i 1)) :
    ∃ t, Reorders q t ∧ Preserves t ∧ (crossings t s).card < (crossings q s).card := by
  have hn : d (q i 0) ≠ d (q i 1) := by omega
  have h0 := hs (q i 0)
  have h1 := hs (q i 1)
  have h2 := hs (q i 2)
  have h3 := hs (q i 3)
  have hb (σ : Equiv.Perm (Fin 4)) (f : V → Bool)
      (hf : Follows (changeRow q i σ) f f) :=
    pair_balance q he i d f hd (fun k hk => by simpa [hk] using hf k) hn
  rcases pair_balance q he i d (fun _ => false) hd (fun _ _ => ⟨rfl, rfl⟩) hn with
    ⟨h02, -, h13, -⟩ | ⟨h03, -, h12, -⟩
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    refine ⟨_, change_order q i σ, preserve_change hp i σ ?_, fewer_crossings hc σ ?_ ?_⟩
    · intro f hf
      have hh : f (q i 0) = f (q i 3) ∧ f (q i 2) = f (q i 1) := by
        simpa [σ, Equiv.swap_apply_def] using hf i
      rcases hb σ f hf with ⟨-, ha, -, hb'⟩ | ⟨hd', -, -, -⟩
      · exact ⟨ha.trans hh.2, ha.symm.trans hh.1⟩
      · omega
    · change s (q i 0) = s (q i 3)
      omega
    · change s (q i 2) = s (q i 1)
      omega
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    refine ⟨_, change_order q i σ, preserve_change hp i σ ?_, fewer_crossings hc σ ?_ ?_⟩
    · intro f hf
      have hh : f (q i 0) = f (q i 2) ∧ f (q i 1) = f (q i 3) := by
        simpa [σ, Equiv.swap_apply_def] using hf i
      rcases hb σ f hf with ⟨hd', -, -, -⟩ | ⟨-, ha, -, hb'⟩
      · omega
      · exact ⟨ha.trans hh.2.symm, hh.1.symm.trans ha⟩
    · change s (q i 0) = s (q i 2)
      omega
    · change s (q i 1) = s (q i 3)
      omega

variable [DecidableEq V]

theorem port_switch (he : EvenTips q) (hp : Preserves q) (i : I) {U S : Finset V}
    (hcl : Closed q U) (hu : ∀ j, q i j ∈ U)
    (s : V → ℤ) (hs : ∀ v, s v = if v ∈ S then 1 else 0)
    (hc : s (q i 0) ≠ s (q i 1))
    (hm : ∀ t, Reorders q t → Preserves t → (crossings q s).card ≤ (crossings t s).card) :
    ¬ Represents q U S ∨ ¬ Represents (changeRow q i flipVisits) U S := by
  by_contra! h
  obtain ⟨⟨a, b, hf, hab⟩, ⟨x, y, hg, hxy⟩⟩ := h
  let d := fun v => if v ∈ U then a v - x v else 0
  have hdi (j) : d (q i j) = a (q i j) - x (q i j) := if_pos (hu _)
  have hsum (j) : a (q i j) + b (q i j) = s (q i j) := (hab _ (hu j)).trans (hs _).symm
  have hsum' (j) : x (q i j) + y (q i j) = s (q i j) := (hxy _ (hu j)).trans (hs _).symm
  have hd (k) (hk : k ≠ i) : d (q k 0) = d (q k 1) ∧ d (q k 2) = d (q k 3) := by
    have hh : x (q k 0) = x (q k 1) ∧ y (q k 2) = y (q k 3) := by simpa [hk] using hg k
    by_cases hmem : q k 0 ∈ U
    · have hu' (j) := hcl k 0 j hmem
      have eq (j) : a (q k j) + b (q k j) = x (q k j) + y (q k j) :=
        (hab _ (hu' j)).trans (hxy _ (hu' j)).symm
      obtain ⟨h0, h1⟩ := hf k
      have := eq 2
      have := eq 3
      simp only [d, if_pos (hu' _)]
      omega
    · have hu' (j) : q k j ∉ U := fun hj => hmem (hcl k j 0 hj)
      simp [d, hu']
  have hg' : x (q i 2) = x (q i 3) ∧ y (q i 0) = y (q i 1) := by
    simpa [flipVisits, Equiv.swap_apply_def] using hg i
  obtain ⟨h0, h1⟩ := hf i
  obtain ⟨t, ht, hp', hc'⟩ := reduce_visits he hp i d s hd
    (fun v => by rw [hs]; split <;> simp)
    (by rw [hdi, hdi]; have := hsum' 0; have := hsum' 1; omega)
    (by rw [hdi, hdi]; have := hsum 2; have := hsum 3; omega) hc
  exact (not_le_of_gt hc') (hm t ht hp')

#print axioms port_switch

end RailBridge.Uniform.FourPorts
