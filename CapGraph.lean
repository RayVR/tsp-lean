import LinkCut
import PortJunction

/-!
# A triangle on three of the four ports

Keep the first port. Connect each other port to its own vertex of a new triangle.
Each triangle vertex gives one new port.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

variable {V E : Type}

/-- The first port does not move. -/
def capPort (a : Port → V) : Port → V ⊕ Fin 3
  | (false, false) => .inl (a (false, false))
  | (false, true) => .inr 0
  | (true, false) => .inr 1
  | (true, true) => .inr 2

theorem cap_mate (a : Port → V) (i : Fin 3) :
    capPort a (mate i) = .inr i := by fin_cases i <;> rfl

def cap (g : E → V × V) (a : Port → V) :
    E ⊕ Fin 3 ⊕ Fin 3 → (V ⊕ Fin 3) × (V ⊕ Fin 3)
  | .inl e => (.inl (g e).1, .inl (g e).2)
  | .inr (.inl i) => (.inl (a (mate i)), .inr i)
  | .inr (.inr i) => (.inr i, .inr (i + 1))

def capEnds (S : Finset (E ⊕ Fin 3 ⊕ Fin 3)) : Finset Port :=
  insert (false, false) (S.toRight.toLeft.image mate)

theorem mate_injective : Function.Injective mate := by
  intro j k e
  revert j k
  decide

theorem cap_ends_mem (S : Finset (E ⊕ Fin 3 ⊕ Fin 3)) (i : Fin 3) :
    mate i ∈ capEnds S ↔ Sum.inr (Sum.inl i) ∈ S := by
  have hn : mate i ≠ (false, false) := by fin_cases i <;> decide
  simp [capEnds, hn, mate_injective.mem_finset_image]

end RailBridge.TwoPort

/-!
# Minimum cut of a capped shore

Each nonconstant cut of a capped regular shore has a minimum of three boundary edges.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

private theorem triangle_two (t : Fin 3 → Bool) (h : ¬ (t 0 = t 1 ∧ t 1 = t 2)) :
    2 ≤ ∑ i : Fin 3, jump (t i) (t (i + 1)) := by
  rw [Fin.sum_univ_three]
  change 2 ≤ jump (t 0) (t 1) + jump (t 1) (t 2) + jump (t 2) (t 0)
  revert h
  cases t 0 <;> cases t 1 <;> cases t 2 <;> decide

private theorem constant_side_three (c : Bool) (t : Fin 3 → Bool)
    (h : ¬ (t 0 = c ∧ t 1 = c ∧ t 2 = c)) :
    3 ≤ (∑ i : Fin 3, jump c (t i)) + ∑ i : Fin 3, jump (t i) (t (i + 1)) := by
  simp only [Fin.sum_univ_three]
  change 3 ≤ jump c (t 0) + jump c (t 1) + jump c (t 2) +
    (jump (t 0) (t 1) + jump (t 1) (t 2) + jump (t 2) (t 0))
  revert h
  cases c <;> cases t 0 <;> cases t 1 <;> cases t 2 <;> decide

private theorem port_sum_split (φ : Port → ℕ) :
    (∑ p : Port, φ p) = φ (false, false) + ∑ i : Fin 3, φ (mate i) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, mate]
  omega

variable {V E : Type} [Fintype E] {g : E → V × V} {a : Port → V}

private theorem boundary_cap (z : V ⊕ Fin 3 → Bool) :
    boundary (cap g a) z = boundary g (z ∘ Sum.inl) +
      (∑ i : Fin 3, jump (z (.inl (a (mate i)))) (z (.inr i))) +
      ∑ i : Fin 3, jump (z (.inr i)) (z (.inr (i + 1))) := by
  rw [boundary, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
  rfl

/-- Each nonconstant Boolean cut of `cap g a` has a minimum of three boundary edges. -/
theorem cap_three (hg : RegularShore g (a ∘ numberPorts)) :
    ∀ z, PathSubtour.Nonconstant z → 3 ≤ boundary (cap g a) z := by
  intro z hz
  rw [boundary_cap]
  let zV : V → Bool := z ∘ Sum.inl
  let t : Fin 3 → Bool := z ∘ Sum.inr
  change 3 ≤ boundary g zV +
    (∑ i : Fin 3, jump (zV (a (mate i))) (t i)) +
    ∑ i : Fin 3, jump (t i) (t (i + 1))
  by_cases hV : PathSubtour.Nonconstant zV
  · have hbd : 2 ≤ boundary g zV := by
      by_contra hlt
      have := (two_links hg zV hV (by omega)).1
      omega
    by_cases hT : t 0 = t 1 ∧ t 1 = t 2
    · have ht : ∀ i : Fin 3, t i = t 0 := by
        intro i
        fin_cases i
        · rfl
        · exact hT.1.symm
        · exact (hT.1.trans hT.2).symm
      let b : Bool := t 0
      let f : V → Bool := fun v => zV v ^^ b
      have hf : ∃ v, f v = true := by
        obtain ⟨u, v, huv⟩ := hV
        by_cases hu : zV u = b
        · refine ⟨v, ?_⟩
          have hv : zV v ≠ b := fun h => huv (hu.trans h.symm)
          cases h1 : zV v <;> cases h2 : b <;> simp_all [f]
        · refine ⟨u, ?_⟩
          cases h1 : zV u <;> cases h2 : b <;> simp_all [f]
      have hcut := hg.cut f hf
      rw [outlet_ports] at hcut
      have hbf : boundary g f = boundary g zV := by
        refine sum_congr rfl fun e _ => ?_
        dsimp only [f]
        cases zV (g e).1 <;> cases zV (g e).2 <;> cases b <;> decide
      have hports : (∑ p : Port, (f (a p)).toNat) ≤
          1 + ∑ i : Fin 3, jump (zV (a (mate i))) (t i) := by
        rw [port_sum_split]
        have h0 : (f (a (false, false))).toNat ≤ 1 := by
          cases f (a (false, false)) <;> decide
        have hm : (∑ i : Fin 3, (f (a (mate i))).toNat) =
            ∑ i : Fin 3, jump (zV (a (mate i))) (t i) := by
          refine sum_congr rfl fun i _ => ?_
          rw [ht i]
          dsimp only [f, b]
          cases zV (a (mate i)) <;> cases t 0 <;> decide
        omega
      omega
    · have htri := triangle_two t hT
      omega
  · let c : Bool := zV (a (false, false))
    have hconst : ∀ v, zV v = c := by
      intro v
      by_contra hne
      exact hV ⟨v, a (false, false), hne⟩
    have hT : ¬ (t 0 = c ∧ t 1 = c ∧ t 2 = c) := by
      rintro ⟨h0, h1, h2⟩
      obtain ⟨x, y, hxy⟩ := hz
      have hall : ∀ u : V ⊕ Fin 3, z u = c := by
        rintro (v | i)
        · exact hconst v
        · fin_cases i <;> assumption
      exact hxy ((hall x).trans (hall y).symm)
    have hspokes : (∑ i : Fin 3, jump (zV (a (mate i))) (t i)) =
        ∑ i : Fin 3, jump c (t i) :=
      sum_congr rfl fun i _ => by rw [hconst]
    have hfour := constant_side_three c t hT
    omega

#print axioms cap_three

end RailBridge.TwoPort

/-!
# Regular shore property of the triangle cap

The triangle cap keeps the regular shore property.
Each new port and its spoke replace one initial port.
Each nonempty subset of the triangle has a minimum of four cut edges.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw
variable {V E : Type} [Fintype E] {g : E → V × V} {a : Port → V}

private theorem cap_outlet (g : E → V × V) (a : Port → V) (f : V ⊕ Fin 3 → Bool) :
    outlet (cap g a) (capPort a ∘ numberPorts) f =
      boundary g (fun v => f (.inl v)) + (f (.inl (a (false, false)))).toNat +
        (∑ i : Fin 3, jump (f (.inl (a (mate i)))) (f (.inr i))) +
        (∑ i : Fin 3, jump (f (.inr i)) (f (.inr (i + 1)))) +
        ∑ i : Fin 3, (f (.inr i)).toNat := by
  rw [outlet_ports, boundary, Fintype.sum_sum_type, Fintype.sum_sum_type, port_sum_split]
  simp only [cap_mate]
  simp only [cap, capPort, boundary]
  omega

private theorem boundary_false (g : E → V × V) : boundary g (fun _ => false) = 0 := by
  simp [boundary, jump]

private theorem port_le_spoke_add (x y : Bool) : x.toNat ≤ jump x y + y.toNat := by
  cases x <;> cases y <;> decide

private theorem triangle_single (k : Fin 3) :
    (∑ i : Fin 3, jump false (decide (i = k))) +
      (∑ i : Fin 3, jump (decide (i = k)) (decide (i + 1 = k))) +
      ∑ i : Fin 3, (decide (i = k)).toNat = 4 := by
  revert k
  decide

private theorem triangle_cut (t : Fin 3 → Bool) (ht : ∃ i, t i = true) :
    4 ≤ (∑ i : Fin 3, jump false (t i)) +
      (∑ i : Fin 3, jump (t i) (t (i + 1))) +
      ∑ i : Fin 3, (t i).toNat := by
  revert ht
  revert t
  decide

/-- The triangle cap keeps the regular shore property. -/
theorem cap_regular (hg : RegularShore g (a ∘ numberPorts)) :
    RegularShore (cap g a) (capPort a ∘ numberPorts) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (e | i | i)
    · exact fun h => hg.loopless e (Sum.inl.inj h)
    · simp [cap]
    · simp only [cap, ne_eq, Sum.inr.injEq]
      fin_cases i <;> decide
  · rintro (v | k) f hf
    · have hR (i : Fin 3) : f (.inr i) = false :=
        Bool.eq_false_iff.mpr fun h => by simpa using (hf (.inr i)).mp h
      have hL : outlet g (a ∘ numberPorts) (fun u => f (.inl u)) = 4 :=
        hg.single v (fun u => f (.inl u)) fun u => by simpa using hf (.inl u)
      rw [outlet_ports, port_sum_split] at hL
      rw [cap_outlet]
      have hjump (x : Bool) : jump x false = x.toNat := by cases x <;> decide
      simp only [hR, hjump, Bool.toNat_false, sum_const_zero, add_zero]
      omega
    · have hL (u : V) : f (.inl u) = false :=
        Bool.eq_false_iff.mpr fun h => by simpa using (hf (.inl u)).mp h
      have hR (i : Fin 3) : f (.inr i) = decide (i = k) := by
        have hi : f (.inr i) = true ↔ i = k := by simpa using hf (.inr i)
        cases h : f (.inr i) <;> simp_all
      rw [cap_outlet]
      simp only [hL, hR, boundary_false, Bool.toNat_false, zero_add]
      exact triangle_single k
  · intro f hf
    by_cases hv : ∃ v : V, f (.inl v) = true
    · have hcut := hg.cut (fun v => f (.inl v)) hv
      rw [outlet_ports, port_sum_split] at hcut
      rw [cap_outlet]
      have hsum : (∑ i : Fin 3, (f (.inl (a (mate i)))).toNat) ≤
          ∑ i : Fin 3, (jump (f (.inl (a (mate i)))) (f (.inr i)) + (f (.inr i)).toNat) :=
        sum_le_sum fun i _ => port_le_spoke_add _ _
      rw [sum_add_distrib] at hsum
      omega
    · have hL (u : V) : f (.inl u) = false :=
        Bool.eq_false_iff.mpr fun h => hv ⟨u, h⟩
      have hR : ∃ i : Fin 3, f (.inr i) = true := by
        obtain ⟨v | i, hi⟩ := hf
        · exact (hv ⟨v, hi⟩).elim
        · exact ⟨i, hi⟩
      rw [cap_outlet]
      simp only [hL, boundary_false, Bool.toNat_false, zero_add]
      exact triangle_cut (fun i => f (.inr i)) hR

#print axioms cap_regular

end RailBridge.TwoPort
