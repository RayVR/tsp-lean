import CubicSlots

/-!
# Edge bits with given vertex parities

If you remove two edges from a 3-edge-connected cubic graph, the graph stays connected.
Induction on the set of unsolved vertices gives edge bits with value `false` on those two edges.
The bits give the required parity at each vertex other than the root.
-/

namespace Hexagon

open Finset RailBridge

private theorem Wiring.edge_ends_mem {V E : Type} (w : Wiring V E) (v : V) (i : Slot) :
    (w.ends (w.edge v i)).1 = v ∨ (w.ends (w.edge v i)).2 = v := by
  rcases hpk : w.port.symm (v, i) with ⟨e', s⟩
  have he' : w.edge v i = e' := by simp [Wiring.edge, hpk]
  have hport : w.port (e', s) = (v, i) := by rw [← hpk, Equiv.apply_symm_apply]
  rw [he']
  cases s
  · left
    simpa [Wiring.ends] using congrArg Prod.fst hport
  · right
    simpa [Wiring.ends] using congrArg Prod.fst hport

private theorem Wiring.exists_slot_of_ends {V E : Type} (w : Wiring V E) {g : E} {v : V}
    (hv : (w.ends g).1 = v ∨ (w.ends g).2 = v) :
    ∃ i, w.edge v i = g := by
  rcases hv with h1 | h2
  · exact ⟨(w.port (g, false)).2, by rw [← h1]; exact w.port_edge g false⟩
  · exact ⟨(w.port (g, true)).2, by rw [← h2]; exact w.port_edge g true⟩

private theorem xor_flip_slot (x0 x1 x2 δ : Bool) (i₀ : Slot) :
    (((if (0 : Slot) = i₀ then x0 ^^ δ else x0) ^^
      (if (1 : Slot) = i₀ then x1 ^^ δ else x1)) ^^
      (if (2 : Slot) = i₀ then x2 ^^ δ else x2)) =
    (((x0 ^^ x1) ^^ x2) ^^ δ) := by
  fin_cases i₀ <;> cases x0 <;> cases x1 <;> cases x2 <;> cases δ <;> rfl

/-- Fix two edge bits at `false`. Use the required vertex parities except at `a`. -/
theorem Wiring.solve_bits {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (w : Wiring V E) (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)
    (e d : E) (a : V) (b : V → Bool) :
    ∃ r : E → Bool, r e = false ∧ r d = false ∧ ∀ v, v ≠ a →
      ((r (w.edge v 0) ^^ r (w.edge v 1)) ^^ r (w.edge v 2)) = b v := by
  have haux : ∀ n (S : Finset V), Sᶜ.card = n → a ∈ S →
      ∃ r : E → Bool, r e = false ∧ r d = false ∧ ∀ v, v ∉ S →
        ((r (w.edge v 0) ^^ r (w.edge v 1)) ^^ r (w.edge v 2)) = b v := by
    intro n
    induction n with
    | zero =>
      intro S hcard _
      refine ⟨fun _ => false, rfl, rfl, fun v hv => ?_⟩
      have hempty : Sᶜ = ∅ := card_eq_zero.mp hcard
      exact absurd (mem_compl.mpr hv) (by simp [hempty])
    | succ n ih =>
      intro S hcard haS
      have hne_compl : Sᶜ.Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne_compl
      let f : V → Bool := fun v => decide (v ∈ S)
      have hnc : PathSubtour.Nonconstant f :=
        ⟨a, x, by simp [f, haS, mem_compl.mp hx]⟩
      have h3 : 3 ≤ boundary w.ends f := hc f hnc
      have hex : ∃ g : E, g ≠ e ∧ g ≠ d ∧ f (w.ends g).1 ≠ f (w.ends g).2 := by
        by_contra hnone
        have hle : boundary w.ends f ≤ 2 := by
          unfold boundary
          have hsub :
              (∑ g : E, jump (f (w.ends g).1) (f (w.ends g).2)) =
                ∑ g ∈ ({e, d} : Finset E), jump (f (w.ends g).1) (f (w.ends g).2) := by
            symm
            refine sum_subset (subset_univ _) fun g _ hg => ?_
            have hge : g ≠ e := fun h => hg (by simp [h])
            have hgd : g ≠ d := fun h => hg (by simp [h])
            have heq : f (w.ends g).1 = f (w.ends g).2 := by
              by_contra hdiff
              exact hnone ⟨g, hge, hgd, hdiff⟩
            simp [jump, heq]
          rw [hsub]
          calc
            (∑ g ∈ ({e, d} : Finset E), jump (f (w.ends g).1) (f (w.ends g).2))
                ≤ ∑ _g ∈ ({e, d} : Finset E), 1 := by
                  refine sum_le_sum fun g _ => ?_
                  unfold jump
                  split_ifs <;> omega
            _ = ({e, d} : Finset E).card := by simp
            _ ≤ 2 := (card_insert_le e {d}).trans (by simp)
        omega
      obtain ⟨g, hge, hgd, hdiff⟩ := hex
      have hv_ex : ∃ v : V, v ∉ S ∧ ((w.ends g).1 = v ∨ (w.ends g).2 = v) ∧
          ∀ z, z ∉ S → z ≠ v → (w.ends g).1 ≠ z ∧ (w.ends g).2 ≠ z := by
        by_cases h1 : (w.ends g).1 ∈ S <;> by_cases h2 : (w.ends g).2 ∈ S
        · exact absurd (by simp [f, h1, h2]) hdiff
        · refine ⟨(w.ends g).2, h2, Or.inr rfl, fun z hz hzv => ?_⟩
          exact ⟨fun h => hz (h ▸ h1), fun h => hzv h.symm⟩
        · refine ⟨(w.ends g).1, h1, Or.inl rfl, fun z hz hzv => ?_⟩
          exact ⟨fun h => hzv h.symm, fun h => hz (h ▸ h2)⟩
        · exact absurd (by simp [f, h1, h2]) hdiff
      obtain ⟨v, hvS, hv_end, hv_other⟩ := hv_ex
      have hcompl_eq : (insert v S)ᶜ = Sᶜ.erase v := by
        ext z
        simp [and_comm]
      have hcard' : (insert v S)ᶜ.card = n := by
        rw [hcompl_eq, card_erase_of_mem (mem_compl.mpr hvS), hcard]
        omega
      obtain ⟨r, hre, hrd, hrv⟩ := ih (insert v S) hcard' (mem_insert_of_mem haS)
      let δ : Bool := ((r (w.edge v 0) ^^ r (w.edge v 1)) ^^ r (w.edge v 2)) ^^ b v
      let r' : E → Bool := fun y => if y = g then r y ^^ δ else r y
      refine ⟨r', ?_, ?_, ?_⟩
      · simp [r', hge.symm, hre]
      · simp [r', hgd.symm, hrd]
      · intro z hzS
        by_cases hzv : z = v
        · subst hzv
          obtain ⟨i₀, hi₀⟩ := w.exists_slot_of_ends hv_end
          have hslot : ∀ i : Slot, r' (w.edge z i) =
              if i = i₀ then r (w.edge z i) ^^ δ else r (w.edge z i) := by
            intro i
            have hiff : w.edge z i = g ↔ i = i₀ :=
              ⟨fun h => w.edge_injective z (h.trans hi₀.symm), fun h => h ▸ hi₀⟩
            simp [r', hiff]
          rw [hslot 0, hslot 1, hslot 2, xor_flip_slot]
          dsimp [δ]
          rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
        · have hne_g : ∀ i : Slot, w.edge z i ≠ g := by
            intro i h
            have hinc := w.edge_ends_mem z i
            rw [h] at hinc
            have hno := hv_other z hzS hzv
            rcases hinc with h1 | h2
            · exact hno.1 h1
            · exact hno.2 h2
          have hsame : ∀ i : Slot, r' (w.edge z i) = r (w.edge z i) := fun i => by
            simp [r', hne_g i]
          rw [hsame 0, hsame 1, hsame 2]
          exact hrv z (by simp [hzS, hzv])
  obtain ⟨r, hre, hrd, hr⟩ := haux ({a} : Finset V)ᶜ.card {a} rfl (mem_singleton_self a)
  exact ⟨r, hre, hrd, fun v hva => hr v (by simp [hva])⟩

#print axioms Wiring.solve_bits

end Hexagon
