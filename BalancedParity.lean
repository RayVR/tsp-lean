import ConnectedLayers
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Parity of three pairwise cycle covers

Three pairwise transitions between three bijections cannot all be single cycles
on an even set. The proof compares their permutation signs.
-/

namespace FractionalCuts

open Finset Equiv.Perm TourCertificate

variable {V I : Type} [Fintype V] [DecidableEq V]

private def fiberCount [Fintype I] (f : I → V) (v : V) : ℕ :=
  #(univ.filter fun i => f i = v)

private theorem sum_edgeUse_atom (i p q : V) :
    (∑ j, edgeUse i j p q) = (if p = i then 1 else 0) + if q = i then 1 else 0 := by
  by_cases hp : p = i <;> by_cases hq : q = i <;>
    simp [edgeUse, hp, hq, sum_add_distrib]

private theorem sum_eq_indicator (i : V) (p : V → Prop) [DecidablePred p] :
    (∑ x, if x = i ∧ p x then 1 else 0) = if p i then 1 else 0 := by
  classical
  by_cases hi : p i
  · rw [Fintype.sum_eq_single i]
    · simp [hi]
    · intro x hxi
      simp [hxi]
  · have hz (x : V) : (if x = i ∧ p x then 1 else 0) = 0 := by
      by_cases hxi : x = i
      · subst x
        simp [hi]
      · simp [hxi]
    simp_rw [hz]
    simp [hi]

private theorem sum_edgeUse_row [Fintype I] (f g : I → V) (i : V) :
    (∑ j, ∑ k, edgeUse i j (f k) (g k)) = fiberCount f i + fiberCount g i := by
  rw [sum_comm]
  simp_rw [sum_edgeUse_atom]
  rw [sum_add_distrib]
  simp [fiberCount, eq_comm]

omit [Fintype V] in
private theorem bijective_of_fiberCount_one [Fintype I] (f : I → V)
    (h : ∀ v, fiberCount f v = 1) : Function.Bijective f := by
  constructor
  · intro x y hxy
    have hc : #(univ.filter fun i => f i = f x) ≤ 1 := by
      change fiberCount f (f x) ≤ 1
      rw [h]
    apply (card_le_one.mp hc) x (by simp) y
    simp [hxy]
  · intro v
    have hc : 0 < #(univ.filter fun i => f i = v) := by
      change 0 < fiberCount f v
      rw [h]
      omega
    obtain ⟨i, hi⟩ := card_pos.mp hc
    exact ⟨i, by simpa using (mem_filter.mp hi).2⟩

private theorem sum_edgeUse_equiv [Fintype I] (a b : I ≃ V) (i j : V) :
    (∑ k, edgeUse i j (a k) (b k)) =
      permEdge (a.symm.trans b : Equiv.Perm V) i j := by
  let F : Equiv.Perm V := a.symm.trans b
  calc
    (∑ k, edgeUse i j (a k) (b k)) = ∑ x, edgeUse i j x (F x) :=
      Fintype.sum_equiv a _ _ (fun k => by simp [F])
    _ = permEdge F i j := by
      rw [show (∑ x, edgeUse i j x (F x)) =
          (∑ x, if x = i ∧ F x = j then 1 else 0) +
            ∑ x, if x = j ∧ F x = i then 1 else 0 by
        simp [edgeUse, sum_add_distrib]]
      rw [sum_eq_indicator, sum_eq_indicator]
      rfl

private theorem cycle_of_same_permEdge (F P : Equiv.Perm V)
    (hP : P.IsCycleOn Set.univ) (hedge : ∀ i j, permEdge F i j = permEdge P i j) :
    F.IsCycleOn Set.univ := by
  have hstep (i : V) : F i = P i ∨ F (P i) = i := by
    have hpos : 0 < permEdge F i (P i) := by
      rw [hedge]
      simp [permEdge]
    by_cases h₁ : F i = P i
    · exact Or.inl h₁
    by_cases h₂ : F (P i) = i
    · exact Or.inr h₂
    simp [permEdge, h₁, h₂] at hpos
  have hPinv (s : V → Bool) (hs : ∀ i, s (F i) = s i) : ∀ i, s (P i) = s i := by
    intro i
    rcases hstep i with h | h
    · rw [← h]
      exact hs i
    · have hi := hs (P i)
      rw [h] at hi
      exact hi.symm
  refine ⟨⟨Set.mapsTo_univ _ _, F.injective.injOn, ?_⟩, ?_⟩
  · intro x _
    obtain ⟨y, hy⟩ := F.surjective x
    exact ⟨y, Set.mem_univ _, hy⟩
  · intro x _ y _
    let s : V → Bool := fun u => decide (F.SameCycle x u)
    have hs : ∀ i, s (F i) = s i := by
      intro i
      simp only [s, sameCycle_apply_right]
    have hp := hPinv s hs
    have hpow (n : ℕ) : s ((P ^ n) x) = s x := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hp, ih]
    have hP' : P.IsCycleOn (↑(univ : Finset V) : Set V) := by simpa using hP
    obtain ⟨n, _, hn⟩ := hP'.exists_pow_eq (mem_univ x) (mem_univ y)
    have hsy : s y = true := by
      rw [← hn, hpow]
      simp [s, SameCycle.rfl]
    exact of_decide_eq_true hsy

/-- A full cycle on an even finite type has negative sign. -/
theorem sign_of_even_full_cycle (hn : 4 ≤ Fintype.card V)
    (heven : Even (Fintype.card V))
    (P : Equiv.Perm V) (hP : P.IsCycleOn Set.univ) :
    P.sign = -1 := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hcycle : P.IsCycle := isCycle_iff_exists_isCycleOn.mpr
    ⟨Set.univ, Set.nontrivial_univ, hP, by simp⟩
  have hsupp : P.support = univ := by
    ext x
    simp only [mem_support, mem_univ, iff_true]
    exact hP.apply_ne Set.nontrivial_univ (Set.mem_univ x)
  rw [hcycle.sign, hsupp, card_univ, heven.neg_one_pow]

/-- Two full cycles cannot have a full-cycle quotient on an even set. -/
theorem no_three_cycle_quotients (hn : 4 ≤ Fintype.card V)
    (heven : Even (Fintype.card V)) (F G : Equiv.Perm V)
    (hF : F.IsCycleOn Set.univ) (hG : G.IsCycleOn Set.univ)
    (hQ : (G * F⁻¹).IsCycleOn Set.univ) : False := by
  have hFs := sign_of_even_full_cycle hn heven F hF
  have hGs := sign_of_even_full_cycle hn heven G hG
  have hQs := sign_of_even_full_cycle hn heven (G * F⁻¹) hQ
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, hFs, hGs] at hQs
  norm_num at hQs

/-- Three bijections cannot make all three pairwise transitions Hamiltonian. -/
theorem no_three_pairwise_hamiltonian_bijections [Fintype I]
    (hn : 4 ≤ Fintype.card V) (heven : Even (Fintype.card V))
    (a b c : I ≃ V)
    (hab : Equiv.Perm.IsCycleOn (a.symm.trans b : Equiv.Perm V) Set.univ)
    (hac : Equiv.Perm.IsCycleOn (a.symm.trans c : Equiv.Perm V) Set.univ)
    (hbc : Equiv.Perm.IsCycleOn (b.symm.trans c : Equiv.Perm V) Set.univ) : False := by
  let F : Equiv.Perm V := a.symm.trans b
  let G : Equiv.Perm V := a.symm.trans c
  have heq : (b.symm.trans c : Equiv.Perm V) = G * F⁻¹ := by
    ext x
    have hinv : F⁻¹ x = a (b.symm x) := by
      apply F.injective
      rw [F.apply_inv_self]
      simp [F]
    rw [Equiv.Perm.mul_apply, hinv]
    simp [G]
  apply no_three_cycle_quotients hn heven F G
  · exact hab
  · exact hac
  · rwa [← heq]

/-- Three one-edge-per-triple covers cannot all be Hamiltonian at even order. -/
theorem no_three_balanced_triangle_covers [Fintype I]
    (hn : 4 ≤ Fintype.card V) (heven : Even (Fintype.card V))
    (a b c : I → V) (P Q R : Equiv.Perm V)
    (hP : P.IsCycleOn Set.univ) (hQ : Q.IsCycleOn Set.univ)
    (hR : R.IsCycleOn Set.univ)
    (hab : ∀ i j, (∑ k, edgeUse i j (a k) (b k)) = permEdge P i j)
    (hbc : ∀ i j, (∑ k, edgeUse i j (b k) (c k)) = permEdge Q i j)
    (hca : ∀ i j, (∑ k, edgeUse i j (c k) (a k)) = permEdge R i j) : False := by
  classical
  have habrow (i : V) : fiberCount a i + fiberCount b i = 2 := by
    calc
      fiberCount a i + fiberCount b i =
          ∑ j, ∑ k, edgeUse i j (a k) (b k) := (sum_edgeUse_row a b i).symm
      _ = ∑ j, permEdge P i j := sum_congr rfl fun j _ => hab i j
      _ = 2 := sum_permEdge_row P i
  have hbcrow (i : V) : fiberCount b i + fiberCount c i = 2 := by
    calc
      fiberCount b i + fiberCount c i =
          ∑ j, ∑ k, edgeUse i j (b k) (c k) := (sum_edgeUse_row b c i).symm
      _ = ∑ j, permEdge Q i j := sum_congr rfl fun j _ => hbc i j
      _ = 2 := sum_permEdge_row Q i
  have hcarow (i : V) : fiberCount c i + fiberCount a i = 2 := by
    calc
      fiberCount c i + fiberCount a i =
          ∑ j, ∑ k, edgeUse i j (c k) (a k) := (sum_edgeUse_row c a i).symm
      _ = ∑ j, permEdge R i j := sum_congr rfl fun j _ => hca i j
      _ = 2 := sum_permEdge_row R i
  have ha (i : V) : fiberCount a i = 1 := by
    have h₁ := habrow i
    have h₂ := hbcrow i
    have h₃ := hcarow i
    omega
  have hb (i : V) : fiberCount b i = 1 := by
    have h₁ := habrow i
    have h₂ := hbcrow i
    have h₃ := hcarow i
    omega
  have hc (i : V) : fiberCount c i = 1 := by
    have h₁ := habrow i
    have h₂ := hbcrow i
    have h₃ := hcarow i
    omega
  let ea : I ≃ V := Equiv.ofBijective a (bijective_of_fiberCount_one a ha)
  let eb : I ≃ V := Equiv.ofBijective b (bijective_of_fiberCount_one b hb)
  let ec : I ≃ V := Equiv.ofBijective c (bijective_of_fiberCount_one c hc)
  let F : Equiv.Perm V := ea.symm.trans eb
  let G : Equiv.Perm V := eb.symm.trans ec
  let H : Equiv.Perm V := ec.symm.trans ea
  have hFedge (i j : V) : permEdge F i j = permEdge P i j := by
    calc
      permEdge F i j = ∑ k, edgeUse i j (ea k) (eb k) :=
        (sum_edgeUse_equiv ea eb i j).symm
      _ = ∑ k, edgeUse i j (a k) (b k) := by rfl
      _ = permEdge P i j := hab i j
  have hGedge (i j : V) : permEdge G i j = permEdge Q i j := by
    calc
      permEdge G i j = ∑ k, edgeUse i j (eb k) (ec k) :=
        (sum_edgeUse_equiv eb ec i j).symm
      _ = ∑ k, edgeUse i j (b k) (c k) := by rfl
      _ = permEdge Q i j := hbc i j
  have hHedge (i j : V) : permEdge H i j = permEdge R i j := by
    calc
      permEdge H i j = ∑ k, edgeUse i j (ec k) (ea k) :=
        (sum_edgeUse_equiv ec ea i j).symm
      _ = ∑ k, edgeUse i j (c k) (a k) := by rfl
      _ = permEdge R i j := hca i j
  have hF : F.IsCycleOn Set.univ := cycle_of_same_permEdge F P hP hFedge
  have hG : G.IsCycleOn Set.univ := cycle_of_same_permEdge G Q hQ hGedge
  have hH : H.IsCycleOn Set.univ := cycle_of_same_permEdge H R hR hHedge
  have hAC : Equiv.Perm.IsCycleOn (ea.symm.trans ec : Equiv.Perm V) Set.univ := by
    have heq : (ea.symm.trans ec : Equiv.Perm V) = H⁻¹ := by
      ext x
      have hinv : H⁻¹ x = ec (ea.symm x) := by
        apply H.injective
        rw [H.apply_inv_self]
        simp [H]
      exact hinv.symm
    rw [heq]
    exact hH.inv
  exact no_three_pairwise_hamiltonian_bijections hn heven ea eb ec hF hAC hG

#print axioms sign_of_even_full_cycle
#print axioms no_three_cycle_quotients
#print axioms no_three_pairwise_hamiltonian_bijections
#print axioms no_three_balanced_triangle_covers

end FractionalCuts
