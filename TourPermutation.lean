import SelectedCutTours
import Mathlib.GroupTheory.Perm.List

open scoped BigOperators

namespace TourDecomposition
open TSPRealTours SelectedCutTours

section DirectCost

variable {V : Type*}

private theorem sum_map_arcs (c : V → V → ℝ) (a z : V) (l : List V) :
    ((arcs a l z).map (fun e => c e.1 e.2)).sum = pathCost c a l z := by
  induction l generalizing a with
  | nil => simp [arcs, pathCost]
  | cons b l ih => simp [arcs_cons, pathCost, ih b]

theorem crossing_eq_pathCost (s : V → Bool) (a z : V) (l : List V) :
    (crossing s a l z : ℝ) = pathCost (fun u v => if s u ≠ s v then 1 else 0) a l z := by
  induction l generalizing a with
  | nil => cases ha : s a <;> cases hz : s z <;> simp [crossing, pathCost, ha, hz]
  | cons b l ih =>
    cases ha : s a <;> cases hb : s b <;> simp [crossing, pathCost, ha, hb, ih b]

private theorem arcs_eq_map {r : V} {l : List V} (f : V → V)
    (h : ∀ i (hi : i < (r :: l).length),
      (l ++ [r])[i]'(by simpa using hi) = f ((r :: l)[i]'hi)) :
    arcs r l r = (r :: l).map (fun x => (x, f x)) := by
  apply List.ext_getElem
  · simp [arcs]
  · intro i _ h2
    have hi : i < (r :: l).length := by simpa using h2
    simp only [arcs, List.getElem_zip, List.getElem_map]
    exact Prod.ext rfl (h i hi)

/-- The sum of arc costs on the tour arc set equals `pathCost`. -/
theorem sum_arcs_eq_pathCost [DecidableEq V] (c : V → V → ℝ) (r : V) (l : List V)
    (ht : IsTour r l) :
    (∑ e ∈ (arcs r l r).toFinset, c e.1 e.2) = pathCost c r l r := by
  have hn : (arcs r l r).Nodup := List.Nodup.of_map _ (arcs_nodup ht).1
  rw [List.sum_toFinset (fun e : V × V => c e.1 e.2) hn]
  exact sum_map_arcs c r r l

end DirectCost

section PermutationBridge

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A tour gives a successor permutation with Boolean connectivity and matching cut count. -/
theorem exists_perm_of_isTour (r : V) (l : List V) (ht : IsTour r l) :
    ∃ σ : Equiv.Perm V,
      (∀ x y : V, (x, y) ∈ arcs r l r ↔ σ x = y) ∧
      (∀ s : V → Bool, (∀ i : V, s (σ i) = s i) → ∀ i j : V, s i = s j) ∧
      (∀ s : V → Bool, (∑ i : V, if s i ≠ s (σ i) then (1 : ℝ) else 0) = (crossing s r l r : ℝ)) := by
  let σ : Equiv.Perm V := (r :: l).formPerm
  have hnd : (r :: l).Nodup := List.nodup_cons.mpr ⟨ht.2.1, ht.1⟩
  have hmem : ∀ v : V, v ∈ r :: l := fun v => List.mem_cons.mpr (ht.2.2 v)
  have harcs : arcs r l r = (r :: l).map (fun x => (x, σ x)) := by
    apply arcs_eq_map σ
    intro i hi
    rw [List.formPerm_apply_getElem (r :: l) hnd i hi]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | rfl
    · rw [List.getElem_append_left hlt]
      simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ hlt)]
    · rw [List.getElem_append_right le_rfl]
      simp
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro x y
    rw [harcs, List.mem_map]
    constructor
    · rintro ⟨u, _, h⟩
      cases h
      rfl
    · intro h
      exact ⟨x, hmem x, Prod.ext rfl h⟩
  · intro s hs
    have hpow : ∀ n : ℕ, s ((σ ^ n) r) = s r := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hs, ih]
    have hconst : ∀ v : V, s v = s r := by
      intro v
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hmem v)
      have hstep := List.formPerm_pow_apply_head r l hnd k
      simp only [Nat.mod_eq_of_lt hk] at hstep
      rw [← hstep, hpow k]
    intro i j
    rw [hconst i, hconst j]
  · intro s
    have huniv : (r :: l).toFinset = Finset.univ := by
      ext v
      simpa using hmem v
    rw [← huniv, List.sum_toFinset _ hnd, crossing_eq_pathCost, ← sum_map_arcs, harcs, List.map_map]
    rfl

/-- A bijection gives a tour from each anchor if no nonconstant coloring respects all arcs. -/
theorem exists_isTour_of_arcFinset (G : Finset (V × V))
    (hfst_inj : Set.InjOn Prod.fst (↑G : Set (V × V)))
    (hsnd_inj : Set.InjOn Prod.snd (↑G : Set (V × V)))
    (hfst_img : G.image Prod.fst = Finset.univ)
    (hsnd_img : G.image Prod.snd = Finset.univ)
    (hconn : ∀ s : V → Bool, (∀ e ∈ G, s e.1 = s e.2) → ∀ i j : V, s i = s j) :
    ∀ r : V, ∃ l : List V, IsTour r l ∧ (arcs r l r).toFinset = G := by
  have hex_out : ∀ x : V, ∃ y : V, (x, y) ∈ G := by
    intro x
    have hx : x ∈ G.image Prod.fst := hfst_img ▸ Finset.mem_univ x
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨b, hab⟩
  let f : V → V := fun x => Classical.choose (hex_out x)
  have hf : ∀ x : V, (x, f x) ∈ G := fun x => Classical.choose_spec (hex_out x)
  have hf_iff : ∀ x y : V, (x, y) ∈ G ↔ f x = y := by
    intro x y
    constructor
    · intro hxy
      exact congrArg Prod.snd (hfst_inj (hf x) hxy rfl)
    · rintro rfl
      exact hf x
  have hf_inj : Function.Injective f := by
    intro x y hxy
    exact congrArg Prod.fst (hsnd_inj (hf x) (hf y) hxy)
  have hf_surj : Function.Surjective f := by
    intro y
    have hy : y ∈ G.image Prod.snd := hsnd_img ▸ Finset.mem_univ y
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨a, (hf_iff a b).mp hab⟩
  let σ : Equiv.Perm V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hG : ∀ x y : V, (x, y) ∈ G ↔ σ x = y := hf_iff
  intro r
  have hret : ∃ k : ℕ, 0 < k ∧ (σ ^ k) r = r := by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (σ ^ n) r)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨b - a, Nat.sub_pos_of_lt hlt, (σ ^ a).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq]
    · refine ⟨a - b, Nat.sub_pos_of_lt hgt, (σ ^ b).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le, heq.symm]
  let k : ℕ := Nat.find hret
  have hk : 0 < k ∧ (σ ^ k) r = r := Nat.find_spec hret
  have hmin : ∀ n < k, ¬(0 < n ∧ (σ ^ n) r = r) := fun n hn => Nat.find_min hret hn
  obtain ⟨m, hkm⟩ := Nat.exists_eq_succ_of_ne_zero hk.1.ne'
  let L : List V := (List.range k).map (fun i => (σ ^ i) r)
  let l : List V := (List.range m).map (fun i => (σ ^ (i + 1)) r)
  have hL_eq : L = r :: l := by
    simp [L, l, hkm, List.range_succ_eq_map, List.map_map]
  have hL_nodup : L.Nodup := by
    refine List.nodup_range.map_on ?_
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      apply hmin (j - i) (by omega)
      refine ⟨Nat.sub_pos_of_lt hlt, (σ ^ i).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hij.symm]
    · rfl
    · exfalso
      apply hmin (i - j) (by omega)
      refine ⟨Nat.sub_pos_of_lt hgt, (σ ^ j).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le, hij]
  have hinv : ∀ v : V, σ v ∈ L ↔ v ∈ L := by
    intro v
    constructor
    · intro hv
      obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hv
      rw [List.mem_range] at hj
      cases j with
      | zero =>
        have hv_eq : v = (σ ^ m) r := σ.injective <| by
          rw [← Equiv.Perm.mul_apply, ← pow_succ', ← show k = m + 1 from hkm, hk.2]
          simpa using hjeq.symm
        rw [hv_eq]
        exact List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), rfl⟩
      | succ j =>
        have hv_eq : v = (σ ^ j) r := σ.injective <| by
          rw [← Equiv.Perm.mul_apply, ← pow_succ']
          exact hjeq.symm
        rw [hv_eq]
        exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
    · intro hv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      rw [List.mem_range] at hi
      by_cases hlt : i + 1 < k
      · exact List.mem_map.mpr ⟨i + 1, List.mem_range.mpr hlt, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
      · have hik : i + 1 = k := by omega
        refine List.mem_map.mpr ⟨0, List.mem_range.mpr hk.1, ?_⟩
        calc (σ ^ 0) r = r := rfl
          _ = (σ ^ k) r := hk.2.symm
          _ = (σ ^ (i + 1)) r := by rw [hik]
          _ = σ ((σ ^ i) r) := by rw [pow_succ', Equiv.Perm.mul_apply]
  have hcov : ∀ v : V, v ∈ L := by
    let s : V → Bool := fun v => decide (v ∈ L)
    have hs : ∀ e ∈ G, s e.1 = s e.2 := by
      rintro ⟨a, b⟩ hab
      have hσ : σ a = b := (hG a b).mp hab
      simp [s, ← hσ, hinv a]
    intro v
    have hv := hconn s hs v r
    have hr : r ∈ L := by
      rw [hL_eq]
      exact List.mem_cons_self
    simpa [s, hr] using hv
  have htour : IsTour r l := by
    rw [hL_eq] at hL_nodup
    obtain ⟨hrl, hl_nodup⟩ := List.nodup_cons.mp hL_nodup
    exact ⟨hl_nodup, hrl, fun v => List.mem_cons.mp (hL_eq ▸ hcov v)⟩
  have harcs : arcs r l r = (r :: l).map (fun x => (x, σ x)) := by
    apply arcs_eq_map σ
    intro i hi
    have hlen : (r :: l).length = k := by
      rw [← hL_eq]
      simp [L]
    have hik : i < k := hlen ▸ hi
    have hget : (r :: l)[i]'hi = (σ ^ i) r := by
      have htmp : (r :: l)[i]'hi = L[i]'(by simp [L, hik]) := by simp [hL_eq]
      rw [htmp]
      simp [L]
    rw [hget]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (hkm ▸ hik)) with hlt | rfl
    · rw [List.getElem_append_left (by simp [l, hlt])]
      simp [l, pow_succ', Equiv.Perm.mul_apply]
    · rw [List.getElem_append_right (by simp [l])]
      simp only [l, List.length_map, List.length_range, Nat.sub_self, List.getElem_singleton]
      calc r = (σ ^ k) r := hk.2.symm
        _ = (σ ^ (i + 1)) r := by rw [hkm]
        _ = σ ((σ ^ i) r) := by rw [pow_succ', Equiv.Perm.mul_apply]
  refine ⟨l, htour, ?_⟩
  ext ⟨x, y⟩
  rw [List.mem_toFinset, harcs, List.mem_map, hG]
  constructor
  · rintro ⟨u, _, h⟩
    cases h
    rfl
  · intro h
    exact ⟨x, hL_eq ▸ hcov x, Prod.ext rfl h⟩

end PermutationBridge

#print axioms sum_arcs_eq_pathCost
#print axioms crossing_eq_pathCost
#print axioms exists_perm_of_isTour
#print axioms exists_isTour_of_arcFinset

end TourDecomposition
