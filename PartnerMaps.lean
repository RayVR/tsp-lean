import PartnerLabels
import BipartitePins
import PartnerPatterns

/-!
# Partner color maps for a bipartite shore

Each bipartite pin system that obeys `LongCuts` gives a 4-regular bipartite
multigraph with minimum cut four.
Two partner label maps give one root permutation `σ`.
For state `0` and state `1`, each map gives a port color map `κ` and a partner
pattern `q`.
-/

namespace CutParityLaw

private def otherPort : Fin 4 → Fin 3 → Fin 4
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
  | 1, 0 => 0 | 1, 1 => 3 | 1, 2 => 2
  | 2, 0 => 3 | 2, 1 => 0 | 2, 2 => 1
  | 3, 0 => 2 | 3, 1 => 1 | 3, 2 => 0

private theorem otherPort_ne (p₀ : Fin 4) (k : Fin 3) : otherPort p₀ k ≠ p₀ := by
  decide +revert

private theorem otherPort_inj (p₀ : Fin 4) : Function.Injective (otherPort p₀) := by
  intro a b
  revert p₀ a b
  decide

private theorem eq_or_exists_otherPort (p₀ j : Fin 4) :
    j = p₀ ∨ ∃ t : Fin 3, j = otherPort p₀ t := by
  decide +revert

private def partnerPattern (p₀ : Fin 4) (k : Fin 3) : Pattern :=
  if k = 1 then (1, decide (p₀ = 1 ∨ p₀ = 3))
  else (0, decide (p₀ = 1 ∨ p₀ = 2))

private theorem partnerPattern_state (p₀ : Fin 4) (k : Fin 3) :
    (partnerPattern p₀ k).1 = 0 ∨ (partnerPattern p₀ k).1 = 1 := by
  unfold partnerPattern
  split_ifs <;> simp

private theorem partnerPattern_eq (p₀ : Fin 4) (k : Fin 3) (hk : k ≠ 0) (j : Fin 4) :
    (if j = p₀ ∨ j = otherPort p₀ k then (2 : Fin 4) else 3) =
      if parity (partnerPattern p₀ k) j then 2 else 3 := by
  decide +revert

private def rootPermFun (j₁ j₂ : Fin 3) : Fin 4 → Fin 4
  | 0 => 0
  | 1 => (-(j₁ + j₂)).succ
  | 2 => j₂.succ
  | 3 => j₁.succ

private theorem rootPermFun_inj {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂) :
    Function.Injective (rootPermFun j₁ j₂) := by
  intro a b
  revert j₁ j₂ hne a b
  decide

/-- Each bipartite pin system that obeys `LongCuts` has a root permutation `σ`
with `σ 0 = 0`.
For state `0` and state `1`, there is a port color map `κ` and a partner
pattern `q` with state `0` or `1`.
The map `κ` is bijective on each vertex different from `(u 0).1` and agrees on
each internal edge.
On each root port `u (σ j)` and on each port of `(u 0).1`, the map `κ` gives
colors `2` and `3` from `(s, false)` and `q`. -/
theorem exists_partner_maps {I B : Type} [Fintype I] [Fintype B] [DecidableEq I]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hu : Function.Bijective (pinList u e))
    (f : I → Bool) (hf : ∀ j, f (u j).1 = true) (he : ∀ b, f (e b).1.1 ≠ f (e b).2.1)
    (hd : LongCuts (lower e) (Prod.fst ∘ u)) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧
      ∀ s : Fin 4, s = 0 ∨ s = 1 →
        ∃ (κ : I → Fin 4 → Fin 4) (q : Pattern),
          (q.1 = 0 ∨ q.1 = 1) ∧
          (∀ i, i ≠ (u 0).1 → Function.Bijective (κ i)) ∧
          (∀ j, κ (u (σ j)).1 (u (σ j)).2 = if parity (s, false) j then 2 else 3) ∧
          (∀ j, κ (u 0).1 j = if parity q j then 2 else 3) ∧
          (∀ b, κ (e b).1.1 (e b).1.2 = κ (e b).2.1 (e b).2.2) := by
  obtain ⟨ends, pin, hX, hY, hcut, hpin_inj, hpin_root, hpin_edge,
    hends_root, hends_true, hends_false⟩ :=
    exists_bipartite_pins_graph hu f hf he hd
  let x₀ : { i : I // f i = true } := ⟨(u 0).1, hf 0⟩
  let y₀ : Option { i : I // f i = false } := none
  let e₀ : Fin 4 ⊕ B := .inl 0
  let pr : Fin 3 → Fin 4 ⊕ B := fun j => .inl j.succ
  let pu : Fin 3 → Fin 4 ⊕ B := fun k => pin (u 0).1 (otherPort (u 0).2 k)
  have he₀ : ends e₀ = (x₀, y₀) := Prod.ext (hends_root 0).1 (hends_root 0).2
  have hpr : ∀ j, (ends (pr j)).2 = y₀ ∧ pr j ≠ e₀ := fun j =>
    ⟨(hends_root j.succ).2, fun h => Fin.succ_ne_zero j (Sum.inl.inj h)⟩
  have hpr_inj : Function.Injective pr := fun _ _ h =>
    Fin.succ_injective _ (Sum.inl.inj h)
  have hpu : ∀ k, (ends (pu k)).1 = x₀ ∧ pu k ≠ e₀ := fun k =>
    ⟨hends_true (u 0).1 (hf 0) (otherPort (u 0).2 k), fun h => by
      have h' : pin (u 0).1 (otherPort (u 0).2 k) = pin (u 0).1 (u 0).2 :=
        h.trans (hpin_root 0).symm
      exact otherPort_ne (u 0).2 k (hpin_inj (u 0).1 h')⟩
  have hpu_inj : Function.Injective pu :=
    (hpin_inj (u 0).1).comp (otherPort_inj (u 0).2)
  obtain ⟨j₁, j₂, hjne, ⟨k₁, hk₁, c₁, hc₁⟩, ⟨k₂, hk₂, c₂, hc₂⟩⟩ :=
    exists_two_partner_labels ends hX hY hcut x₀ y₀ e₀ pr pu
      he₀ hpr hpr_inj hpu hpu_inj
  let σ : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective (rootPermFun j₁ j₂)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨rootPermFun_inj hjne, rfl⟩)
  have hσ0 : σ 0 = 0 := rfl
  have hσ2 : σ 2 = j₂.succ := rfl
  have hσ3 : σ 3 = j₁.succ := rfl
  have hbuild : ∀ {jr k : Fin 3} {c : Fin 4 ⊕ B → Fin 4} {s : Fin 4},
      k ≠ 0 →
      PartnerLabels ends x₀ y₀ e₀ pr pu jr k c →
      (∀ j : Fin 4, (σ j = 0 ∨ σ j = jr.succ) ↔ parity (s, false) j = true) →
      ∃ (κ : I → Fin 4 → Fin 4) (q : Pattern),
        (q.1 = 0 ∨ q.1 = 1) ∧
        (∀ i, i ≠ (u 0).1 → Function.Bijective (κ i)) ∧
        (∀ j, κ (u (σ j)).1 (u (σ j)).2 = if parity (s, false) j then 2 else 3) ∧
        (∀ j, κ (u 0).1 j = if parity q j then 2 else 3) ∧
        (∀ b, κ (e b).1.1 (e b).1.2 = κ (e b).2.1 (e b).2.2) := by
    intro jr k c s hk hc hrootIff
    refine ⟨fun i p => c (pin i p), partnerPattern (u 0).2 k,
      partnerPattern_state (u 0).2 k, ?_, ?_, ?_, ?_⟩
    · intro i hi
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro p₁ p₂ hp
      cases hfi : f i with
      | true =>
        have hx : (⟨i, hfi⟩ : { i : I // f i = true }) ≠ x₀ :=
          fun h => hi (congrArg Subtype.val h)
        exact hpin_inj i (hc.1 ⟨i, hfi⟩ hx (pin i p₁) (pin i p₂)
          (hends_true i hfi p₁) (hends_true i hfi p₂) hp)
      | false =>
        have hy : some (⟨i, hfi⟩ : { i : I // f i = false }) ≠ y₀ :=
          Option.some_ne_none _
        exact hpin_inj i (hc.2.1 (some ⟨i, hfi⟩) hy (pin i p₁) (pin i p₂)
          (hends_false i hfi p₁) (hends_false i hfi p₂) hp)
    · intro j
      dsimp only
      rw [hpin_root (σ j)]
      have hrootVal : ∀ m : Fin 4, c (.inl m) = if m = 0 ∨ m = jr.succ then 2 else 3 := by
        intro m
        refine Fin.cases ?_ ?_ m
        · simp [hc.2.2.1, e₀]
        · intro t
          have ht : (t.succ = 0 ∨ t.succ = jr.succ) ↔ t = jr := by
            simp [Fin.succ_ne_zero]
          simpa only [pr, ht] using hc.2.2.2.1 t
      rw [hrootVal (σ j)]
      exact if_congr (hrootIff j) rfl rfl
    · intro j
      dsimp only
      have hportVal : c (pin (u 0).1 j) =
          if j = (u 0).2 ∨ j = otherPort (u 0).2 k then 2 else 3 := by
        rcases eq_or_exists_otherPort (u 0).2 j with rfl | ⟨t, rfl⟩
        · rw [hpin_root 0]
          simpa [e₀] using hc.2.2.1
        · have ht : (otherPort (u 0).2 t = (u 0).2 ∨
              otherPort (u 0).2 t = otherPort (u 0).2 k) ↔ t = k := by
            simp [otherPort_ne, (otherPort_inj (u 0).2).eq_iff]
          simpa only [pu, ht] using hc.2.2.2.2 t
      rw [hportVal]
      exact partnerPattern_eq (u 0).2 k hk j
    · intro b
      dsimp only
      rw [(hpin_edge b).1, (hpin_edge b).2]
  refine ⟨σ, hσ0, fun s hs => ?_⟩
  rcases hs with rfl | rfl
  · refine hbuild hk₁ hc₁ fun j => ?_
    have hj : (σ j = 0 ∨ σ j = j₁.succ) ↔ j = 0 ∨ j = 3 :=
      or_congr (by rw [← hσ0]; exact σ.injective.eq_iff)
        (by rw [← hσ3]; exact σ.injective.eq_iff)
    rw [hj]
    fin_cases j <;> decide
  · refine hbuild hk₂ hc₂ fun j => ?_
    have hj : (σ j = 0 ∨ σ j = j₂.succ) ↔ j = 0 ∨ j = 2 :=
      or_congr (by rw [← hσ0]; exact σ.injective.eq_iff)
        (by rw [← hσ2]; exact σ.injective.eq_iff)
    rw [hj]
    fin_cases j <;> decide

#print axioms exists_partner_maps

end CutParityLaw
