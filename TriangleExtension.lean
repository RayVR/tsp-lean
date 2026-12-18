import SubdivideArc
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# A local extension of a Hamilton cycle

A two-edge exchange creates an edge that accepts one new city.
-/

namespace FractionalCuts

open Equiv Finset Function Set TourCertificate

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem split_cycle_two_orbits {P : Equiv.Perm V} {a c y : V}
    (hP : P.IsCycleOn Set.univ) (hac : a ≠ c) (hcy : P c = y) (hya : y ≠ a) :
    let R := P * Equiv.swap a c
    (¬ R.SameCycle a c) ∧ ∀ z, R.SameCycle a z ∨ R.SameCycle c z := by
  let R := P * Equiv.swap a c
  have hcover : ∀ z, R.SameCycle a z ∨ R.SameCycle c z := by
    intro z
    have hexA : ∃ n : ℕ, (P ^ n) z = a :=
      (hP.2 (Set.mem_univ z) (Set.mem_univ a)).exists_nat_pow_eq
    have hex : ∃ n : ℕ, (P ^ n) z = a ∨ (P ^ n) z = c := by
      obtain ⟨n, hn⟩ := hexA
      exact ⟨n, Or.inl hn⟩
    let m := Nat.find hex
    have hm := Nat.find_spec hex
    have hpow : (R ^ m) z = (P ^ m) z := by
      apply pow_mul_swap_eq P a c z m
      intro k hk
      have hmin := Nat.find_min hex hk
      push_neg at hmin
      exact hmin
    rcases hm with hm | hm
    · exact Or.inl (show R.SameCycle z a from ⟨(m : ℕ), hpow.trans hm⟩).symm
    · exact Or.inr (show R.SameCycle z c from ⟨(m : ℕ), hpow.trans hm⟩).symm
  refine ⟨?_, hcover⟩
  intro hacR
  letI : Nontrivial V := ⟨⟨a, c, hac⟩⟩
  have hRa : R a ≠ a := by
    simp only [R, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hcy]
    exact hya
  have hRcycle : R.IsCycle := by
    refine ⟨a, hRa, ?_⟩
    intro z _
    rcases hcover z with hz | hz
    · exact hz
    · exact hacR.trans hz
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hPcycle : P.IsCycle := isCycle_of_isCycleOn_univ hcard hP
  have hsuppP : P.support = Finset.univ := by
    ext z
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    exact hP.apply_ne Set.nontrivial_univ (Set.mem_univ z)
  have hsuppR : R.support = Finset.univ := by
    ext z
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    have haz : R.SameCycle a z := by
      rcases hcover z with hz | hz
      · exact hz
      · exact hacR.trans hz
    intro hz
    exact hRa (haz.apply_eq_self_iff.mpr hz)
  have hsignR := hRcycle.sign
  have hsignP := hPcycle.sign
  rw [hsuppR, Finset.card_univ] at hsignR
  rw [hsuppP, Finset.card_univ] at hsignP
  have hmul : Equiv.Perm.sign R = Equiv.Perm.sign P * Equiv.Perm.sign (Equiv.swap a c) := by
    simp only [R, Equiv.Perm.sign_mul]
  rw [hsignR, hsignP, Equiv.Perm.sign_swap hac] at hmul
  simp at hmul

/-- A two-edge exchange followed by subdivision adds one city to a Hamilton cycle. -/
theorem triangle_extension {P : Equiv.Perm V} {a c x y : V}
    (hP : P.IsCycleOn Set.univ) (hac : a ≠ c)
    (hax : P a = x) (hcy : P c = y) (hxc : x ≠ c) (hya : y ≠ a) :
    ∃ P' : Equiv.Perm (Option V),
      P'.IsCycleOn Set.univ ∧
      (∀ i j, permEdge P' (some i) (some j) + edgeUse i j a x + edgeUse i j c y =
        permEdge P i j + edgeUse i j a c) ∧
      ∀ i, permEdge P' none (some i) =
        (if i = x then 1 else 0) + (if i = y then 1 else 0) := by
  classical
  have hnontrivial : (Set.univ : Set V).Nontrivial :=
    ⟨a, Set.mem_univ a, c, Set.mem_univ c, hac⟩
  have hxa : x ≠ a := by
    rw [← hax]
    exact hP.apply_ne hnontrivial (Set.mem_univ a)
  have hyc : y ≠ c := by
    rw [← hcy]
    exact hP.apply_ne hnontrivial (Set.mem_univ c)
  have hxy : x ≠ y := by
    intro h
    apply hac
    apply P.injective
    rw [hax, hcy, h]
  let R := P * Equiv.swap a c
  obtain ⟨hsepR, hcoverR⟩ := split_cycle_two_orbits hP hac hcy hya
  have hRa : R a = y := by simp [R, hcy]
  have hRc : R c = x := by simp [R, hax]
  let S := reverseSecondOrbit R a c
  have hSa : S a = y := by
    rw [reverseSecondOrbit_apply hsepR hcoverR, if_pos Equiv.Perm.SameCycle.rfl]
    exact hRa
  have hcxR : R.SameCycle c x := ⟨(1 : ℤ), by simpa using hRc⟩
  have haxR : ¬ R.SameCycle a x := fun h => hsepR (h.trans hcxR.symm)
  have hSx : S x = c := by
    rw [reverseSecondOrbit_apply hsepR hcoverR, if_neg haxR, ← hRc,
      Equiv.Perm.inv_apply_self]
  have hcyclesS := reverseSecondOrbit_cycles hsepR hcoverR
  have hsepS := reverseSecondOrbit_separate hsepR hcoverR
  have hxcS : S.SameCycle x c := ⟨(1 : ℤ), by simpa using hSx⟩
  have hsepSx : ¬ S.SameCycle a x := fun h => hsepS (h.trans hxcS)
  have hcoverSx : ∀ z, S.SameCycle a z ∨ S.SameCycle x z := by
    intro z
    rcases hcyclesS z with hz | hz
    · exact Or.inl hz
    · exact Or.inr (hxcS.trans hz)
  let Q := S * Equiv.swap a x
  have hQcycle : Q.IsCycleOn Set.univ := merge_two_cycles S hsepSx hcoverSx
  have hQx : Q x = y := by simp [Q, hac, hxc, hxa, hSa]
  have hQedges : ∀ i j,
      permEdge Q i j + edgeUse i j a x + edgeUse i j c y =
        permEdge P i j + edgeUse i j a c + edgeUse i j x y := by
    intro i j
    have hR := permEdge_mul_swap P hac i j
    have hQ := permEdge_mul_swap S hxa.symm i j
    have hSR := reverseSecondOrbit_permEdge hsepR hcoverR i j
    rw [hax, hcy] at hR
    change permEdge Q i j + edgeUse a (S a) i j + edgeUse x (S x) i j =
      permEdge S i j + edgeUse a (S x) i j + edgeUse x (S a) i j at hQ
    rw [hSa, hSx, hSR] at hQ
    rw [edgeUse_transpose a x i j, edgeUse_transpose c y i j,
      edgeUse_transpose a y i j, edgeUse_transpose c x i j] at hR
    rw [edgeUse_comm x c i j, edgeUse_transpose c x i j,
      edgeUse_transpose a y i j, edgeUse_transpose a c i j,
      edgeUse_transpose x y i j] at hQ
    omega
  have hcard : 4 ≤ Fintype.card V := by
    have hs : ({a, c, x, y} : Finset V).card = 4 := by
      simp [hac, hxa.symm, hya.symm, hxc.symm, hyc.symm, hxy]
    calc
      4 = ({a, c, x, y} : Finset V).card := hs.symm
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card V := Finset.card_univ
  have hQy : Q y ≠ x := by
    intro hyx
    have hQf : Q.IsCycleOn (Finset.univ : Finset V) := by
      simpa only [Finset.coe_univ] using hQcycle
    have hpow : (Q ^ 2) x = x := by
      rw [pow_two, Equiv.Perm.mul_apply, hQx, hyx]
    have hdvd : Fintype.card V ∣ 2 :=
      (hQf.pow_apply_eq (Finset.mem_univ x)).mp hpow
    have hle : Fintype.card V ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hQedge : permEdge Q x y = 1 := by simp [permEdge, hQx, hQy]
  refine ⟨subdivideArc Q x y, subdivideArc_isCycleOn (by omega) hQcycle hQedge, ?_, ?_⟩
  · intro i j
    have hold := subdivideArc_old_edges hQedge i j
    have htotal := hQedges i j
    omega
  · exact subdivideArc_new_edges hQedge

#print axioms triangle_extension

end FractionalCuts
