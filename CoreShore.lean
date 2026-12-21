import PortOrder
import EvenPairing
import CoreWalk

/-!
# Core cut and outer stars

A proper subset `U` of the core `K` has four edges in the core cut.
Each cut that extends this partition of the core has five or more edges.
Then one outer star has endpoints in `U` and its complement.
-/

namespace RailBridge.Uniform
open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}
variable {K : Finset V}
    (s : ∀ i : {v : V // v ∉ K}, Fin 4 ≃ ↥(border g {i.val}))

omit [DecidableEq E] in
private def extendShore (U : Finset V) : Finset V :=
  univ.filter fun v => if hv : v ∉ K then tip g v (s ⟨v, hv⟩ 0).val ∈ U else v ∈ U

omit [DecidableEq E] in
private lemma mem_extendShore_of_mem {U : Finset V} {v : V} (hv : v ∈ K) :
    v ∈ extendShore s U ↔ v ∈ U := by
  simp [extendShore, hv]

omit [DecidableEq E] in
private lemma mem_extendShore_of_not_mem {U : Finset V} {v : V} (hv : v ∉ K) :
    v ∈ extendShore s U ↔ tip g v (s ⟨v, hv⟩ 0).val ∈ U := by
  simp [extendShore, hv]

omit [DecidableEq E] in
private lemma spoke_not_mem_border (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    {U : Finset V}
    (hns : ¬ FourPorts.Splits
      (fun (i : {v : V // v ∉ K}) (j : Fin 4) => tip g i.val (s i j).val) U)
    {v : V} (hv : v ∉ K) {e : E} (hev : e ∈ border g {v}) :
    e ∉ border g (extendShore s U) := by
  let i : {x : V // x ∉ K} := ⟨v, hv⟩
  obtain ⟨j, hj⟩ := (s i).surjective ⟨e, hev⟩
  have hje : (s i j).val = e := congrArg Subtype.val hj
  have h0 : tip g v e ∈ U ↔ tip g v (s i 0).val ∈ U := by
    constructor
    · intro h1
      by_contra h2
      exact hns ⟨i, j, 0, by simpa [i, hje] using h1, h2⟩
    · intro h1
      by_contra h2
      exact hns ⟨i, 0, j, h1, by simpa [i, hje] using h2⟩
  have hge := (tip_edge hev).2
  have htK : tip g v e ∈ K := by
    rcases hge with h | h <;> rcases hi e with h1 | h2 <;> simp_all
  have hside : v ∈ extendShore s U ↔ tip g v e ∈ extendShore s U := by
    rw [mem_extendShore_of_not_mem s hv, mem_extendShore_of_mem s htK, h0]
  rw [mem_border, not_not]
  rcases hge with h | h
  · simpa [h] using hside
  · simpa [h] using hside.symm

include s in
theorem split_shore (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (U : Finset V) (hu : U ⊆ K)
    (hext : ∀ W : Finset V, W ∩ K = U → 5 ≤ (border g W).card)
    (h4 : (inside g K ∩ border g U).card = 4) :
    FourPorts.Splits (fun (i : {v : V // v ∉ K}) (j : Fin 4) => tip g i.val (s i j).val) U := by
  by_contra hns
  let W := extendShore s U
  have hWK : W ∩ K = U := by
    ext v
    exact ⟨fun h => (mem_extendShore_of_mem s (mem_inter.mp h).2).mp (mem_inter.mp h).1,
      fun h => mem_inter.mpr ⟨(mem_extendShore_of_mem s (hu h)).mpr h, hu h⟩⟩
  have hborder : border g W = inside g K ∩ border g U := by
    ext e
    by_cases h1 : (g e).1 ∈ K
    · by_cases h2 : (g e).2 ∈ K
      · simp only [W, mem_inter, mem_inside, mem_border, h1, h2, true_and,
          mem_extendShore_of_mem s h1, mem_extendShore_of_mem s h2]
      · have hev : e ∈ border g {(g e).2} := by
          simp only [mem_border, mem_singleton, iff_true]
          exact fun h => h2 (h ▸ h1)
        have hnotW : e ∉ border g W := spoke_not_mem_border s hi hns h2 hev
        simp [hnotW, h2]
    · have h2 : (g e).2 ∈ K := (hi e).resolve_left h1
      have hev : e ∈ border g {(g e).1} := by
        simp only [mem_border, mem_singleton, true_iff]
        exact fun h => h1 (h ▸ h2)
      have hnotW : e ∉ border g W := spoke_not_mem_border s hi hns h1 hev
      simp [hnotW, h1]
  have hge := hext W hWK
  rw [hborder, h4] at hge
  omega

#print axioms split_shore

end RailBridge.Uniform

/-!
# Parity of tips on a core cut

Each edge has one or two endpoints in `K`.
Each vertex in the complement of `K` has a bijection `s` from `Fin 4` to its cut edges.
Let `U` be a subset of `K` in an even graph.
If the core cut of `U` has four edges, then the sum of tips in `U` is zero in `ZMod 2`.
-/

namespace RailBridge.Uniform
open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}
variable {K : Finset V}
    (s : ∀ i : {v : V // v ∉ K}, Fin 4 ≃ ↥(border g {i.val}))

omit [Fintype V] in
private lemma edge_tip_contrib (K U : Finset V) (hu : U ⊆ K) {e : E}
    (hi : (g e).1 ∈ K ∨ (g e).2 ∈ K) :
    let f : E → V → ZMod 2 := fun e v => if v ∈ K then 0 else if tip g v e ∈ U then 1 else 0
    (f e (g e).1 + f e (g e).2) +
        (if e ∈ inside g K ∩ border g U then (1 : ZMod 2) else 0) =
      (if (g e).1 ∈ U then (1 : ZMod 2) else 0) +
        (if (g e).2 ∈ U then (1 : ZMod 2) else 0) := by
  dsimp only
  simp only [mem_inter, mem_inside, mem_border]
  by_cases h1 : (g e).1 ∈ K <;> by_cases h2 : (g e).2 ∈ K
  · by_cases hu1 : (g e).1 ∈ U <;> by_cases hu2 : (g e).2 ∈ U <;>
      simp [h1, h2, hu1, hu2, zmod_two_double]
  · have hu2 : (g e).2 ∉ U := fun h => h2 (hu h)
    have hne : (g e).1 ≠ (g e).2 := fun h => h2 (h ▸ h1)
    simp [h1, h2, hu2, tip, hne]
  · have hu1 : (g e).1 ∉ U := fun h => h1 (hu h)
    simp [h1, h2, hu1, tip]
  · exact (hi.elim h1 h2).elim

include s in
/-- The number of spokes with an endpoint in `U` is zero in `ZMod 2`. -/
theorem tip_incidence (hi : ∀ e, (g e).1 ∈ K ∨ (g e).2 ∈ K)
    (he : EvenState g univ)
    (U : Finset V) (hu : U ⊆ K)
    (h4 : (inside g K ∩ border g U).card = 4) :
    (∑ i : {v : V // v ∉ K}, ∑ j, if tip g i.val (s i j).val ∈ U then (1 : ZMod 2) else 0) = 0 := by
  let f : E → V → ZMod 2 := fun e v => if v ∈ K then 0 else if tip g v e ∈ U then 1 else 0
  have hsum : (∑ e : E, (f e (g e).1 + f e (g e).2)) = 0 := by
    have htotal : (∑ e : E, (f e (g e).1 + f e (g e).2)) +
        ∑ e : E, (if e ∈ inside g K ∩ border g U then (1 : ZMod 2) else 0) = 0 := by
      rw [← sum_add_distrib]
      have hcongr : (∑ e : E, ((f e (g e).1 + f e (g e).2) +
          if e ∈ inside g K ∩ border g U then (1 : ZMod 2) else 0)) =
          ∑ e ∈ (univ : Finset E),
            ((if (g e).1 ∈ U then (1 : ZMod 2) else 0) +
              (if (g e).2 ∈ U then (1 : ZMod 2) else 0)) :=
        sum_congr rfl fun e _ => edge_tip_contrib K U hu (hi e)
      rw [hcongr]
      exact he (fun v => if v ∈ U then (1 : ZMod 2) else 0)
    have hcore : (∑ e : E, if e ∈ inside g K ∩ border g U then (1 : ZMod 2) else 0) = 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one, h4]
      rfl
    rw [hcore, add_zero] at htotal
    exact htotal
  have hinc := incidence_sum g univ f
  rw [hsum] at hinc
  have hsplit : (∑ v : V, ∑ e ∈ univ ∩ border g {v}, f e v) =
      ∑ v ∈ Kᶜ, ∑ e ∈ border g {v}, if tip g v e ∈ U then (1 : ZMod 2) else 0 := by
    have hkc : (Kᶜ : Finset V) = univ.filter (fun v => v ∉ K) := by
      ext v
      simp
    rw [hkc, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    rw [univ_inter]
    by_cases hv : v ∈ K <;> simp [f, hv]
  rw [hsplit] at hinc
  have hre : (∑ i : {v : V // v ∉ K}, ∑ j, if tip g i.val (s i j).val ∈ U then (1 : ZMod 2) else 0) =
      ∑ v ∈ Kᶜ, ∑ e ∈ border g {v}, if tip g v e ∈ U then (1 : ZMod 2) else 0 := by
    rw [sum_subtype Kᶜ (fun _ => mem_compl)]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_coe_sort (border g {i.val}) (fun e => if tip g i.val e ∈ U then (1 : ZMod 2) else 0)]
    exact Equiv.sum_comp (s i) (fun e : ↥(border g {i.val}) =>
      if tip g i.val e.val ∈ U then (1 : ZMod 2) else 0)
  exact hre.trans hinc.symm

#print axioms tip_incidence

end RailBridge.Uniform
