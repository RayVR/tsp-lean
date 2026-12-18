import PhaseBoundsFour
import InducedPrice
import SquareCompletion

/-!
# Metric prices for square rules

The distance-three relation defines a bipartite graph on opposite parity classes.
An objective below the local price bounds prevents degree three, rectangles,
and hexagons.
-/

namespace FractionalCuts

open Finset CutObjectives

noncomputable section

/-- Slots are related when their values have the specified distance. -/
def farSlots {V : Type} (d : V → V → ℕ) (r : ℕ)
    (a b : Fin 4 → Option V) (i j : Fin 4) : Prop :=
  ∃ u v, a i = some u ∧ b j = some v ∧ d u v = r

variable {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} {d : V → V → ℕ} {p : V → Bool}

omit [Fintype V] [DecidableEq V] in
private theorem distance_pos_of_phase_ne
    (hp : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    {u v : V} (hphase : p u ≠ p v) : 1 ≤ d u v := by
  have h := hp u v
  rw [if_neg hphase] at h
  omega

omit [Fintype V] [DecidableEq V] in
private theorem distance_two_of_phase_eq
    (hp : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    {u v : V} (hphase : p u = p v) (hpos : 0 < d u v) : 2 ≤ d u v := by
  have h := hp u v
  rw [if_pos hphase] at h
  omega

/-- The distance-three slot graph satisfies the square rules below ten. -/
theorem SubtourFeasible.square_rules (hx : SubtourFeasible x)
    (hs : ∀ u v, d u v = d v u) (hd : ∀ u, d u u = 0)
    (ht : ∀ u v w, d u w ≤ d u v + d v w)
    (hp : ∀ u v, d u v % 2 = if p u = p v then 0 else 1)
    (a b : Fin 4 → Option V)
    (hphaseA : ∀ i u, a i = some u → p u = false)
    (hphaseB : ∀ i u, b i = some u → p u = true)
    (hsepA : ∀ i j u v, a i = some u → a j = some v → i ≠ j → 0 < d u v)
    (hsepB : ∀ i j u v, b i = some u → b j = some v → i ≠ j → 0 < d u v)
    (b₀ : ℝ)
    (hlarge : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → b₀ ≤ cutWeight x S)
    (hf : objective (fun u v ↦ (d u v : ℝ)) x < 10)
    (hthree : objective (fun u v ↦ (d u v : ℝ)) x < (2 + b₀ / 2) * 3) :
    SquareRules (farSlots d 3 a b) := by
  have hAzero {i j : Fin 4} {u v : V}
      (hi : a i = some u) (hj : a j = some v) (hz : d u v = 0) : i = j := by
    by_contra hij
    have := hsepA i j u v hi hj hij
    omega
  have hBzero {i j : Fin 4} {u v : V}
      (hi : b i = some u) (hj : b j = some v) (hz : d u v = 0) : i = j := by
    by_contra hij
    have := hsepB i j u v hi hj hij
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k l hj hk hl
    rcases hj with ⟨u, vj, hu, hvj, huvj⟩
    rcases hk with ⟨u', vk, hu', hvk, huvk⟩
    rcases hl with ⟨u'', vl, hu'', hvl, huvl⟩
    have huu' : u = u' := Option.some.inj (hu.symm.trans hu')
    have huu'' : u = u'' := Option.some.inj (hu.symm.trans hu'')
    subst u'
    subst u''
    rcases hx.three_star_zero hs hd ht hp hf u vj vk vl huvj huvk huvl with
      h | h | h
    · exact Or.inl (hBzero hvj hvk h)
    · exact Or.inr (Or.inl (hBzero hvj hvl h))
    · exact Or.inr (Or.inr (hBzero hvk hvl h))
  · intro j i k l hi hk hl
    rcases hi with ⟨ui, v, hui, hv, huiv⟩
    rcases hk with ⟨uk, v', huk, hv', hukv⟩
    rcases hl with ⟨ul, v'', hul, hv'', hulv⟩
    have hvv' : v = v' := Option.some.inj (hv.symm.trans hv')
    have hvv'' : v = v'' := Option.some.inj (hv.symm.trans hv'')
    subst v'
    subst v''
    have hki : d v uk = 3 := by rw [hs]; exact hukv
    have hli : d v ul = 3 := by rw [hs]; exact hulv
    have hii : d v ui = 3 := by rw [hs]; exact huiv
    rcases hx.three_star_zero hs hd ht hp hf v ui uk ul hii hki hli with
      h | h | h
    · exact Or.inl (hAzero hui huk h)
    · exact Or.inr (Or.inl (hAzero hui hul h))
    · exact Or.inr (Or.inr (hAzero huk hul h))
  · intro i k j l hij hil hkj hkl
    rcases hij with ⟨ui, vj, hui, hvj, hij⟩
    rcases hil with ⟨ui', vl, hui', hvl, hil⟩
    rcases hkj with ⟨uk, vj', huk, hvj', hkj⟩
    rcases hkl with ⟨uk', vl', huk', hvl', hkl⟩
    have huiEq : ui = ui' := Option.some.inj (hui.symm.trans hui')
    have hukEq : uk = uk' := Option.some.inj (huk.symm.trans huk')
    have hvjEq : vj = vj' := Option.some.inj (hvj.symm.trans hvj')
    have hvlEq : vl = vl' := Option.some.inj (hvl.symm.trans hvl')
    subst ui'
    subst uk'
    subst vj'
    subst vl'
    rcases hx.three_rectangle_zero hs hd ht hp hf ui uk vj vl hij hil hkj hkl with h | h
    · exact Or.inl (hAzero hui huk h)
    · exact Or.inr (hBzero hvj hvl h)
  · intro i j k l m n him hin hjl hjn hkl hkm
    rcases him with ⟨ui, vm, hui, hvm, him⟩
    rcases hin with ⟨ui', vn, hui', hvn, hin⟩
    rcases hjl with ⟨uj, vl, huj, hvl, hjl⟩
    rcases hjn with ⟨uj', vn', huj', hvn', hjn⟩
    rcases hkl with ⟨uk, vl', huk, hvl', hkl⟩
    rcases hkm with ⟨uk', vm', huk', hvm', hkm⟩
    have huiEq : ui = ui' := Option.some.inj (hui.symm.trans hui')
    have hujEq : uj = uj' := Option.some.inj (huj.symm.trans huj')
    have hukEq : uk = uk' := Option.some.inj (huk.symm.trans huk')
    have hvlEq : vl = vl' := Option.some.inj (hvl.symm.trans hvl')
    have hvmEq : vm = vm' := Option.some.inj (hvm.symm.trans hvm')
    have hvnEq : vn = vn' := Option.some.inj (hvn.symm.trans hvn')
    subst ui'
    subst uj'
    subst uk'
    subst vl'
    subst vm'
    subst vn'
    by_contra hdistinct
    push_neg at hdistinct
    rcases hdistinct with ⟨hij, hik, hjk, hlm, hln, hmn⟩
    let A : Fin 3 → V := ![ui, uj, uk]
    let B : Fin 3 → V := ![vl, vm, vn]
    let IA : Fin 3 → Fin 4 := ![i, j, k]
    let IB : Fin 3 → Fin 4 := ![l, m, n]
    have hIAinj : Function.Injective IA := by
      intro s t
      fin_cases s <;> fin_cases t <;>
        simp [IA, hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk]
    have hIBinj : Function.Injective IB := by
      intro s t
      fin_cases s <;> fin_cases t <;>
        simp [IB, hlm, hln, hmn, Ne.symm hlm, Ne.symm hln, Ne.symm hmn]
    have hAslot (t : Fin 3) : a (IA t) = some (A t) := by
      fin_cases t <;> simp [IA, A, hui, huj, huk]
    have hBslot (t : Fin 3) : b (IB t) = some (B t) := by
      fin_cases t <;> simp [IB, B, hvl, hvm, hvn]
    have hpair (t : Fin 3) : 1 ≤ d (A t) (B t) := by
      apply distance_pos_of_phase_ne hp
      have hfalse : p (A t) = false := by
        fin_cases t <;> simp [A, hphaseA _ _ hui, hphaseA _ _ huj, hphaseA _ _ huk]
      have htrue : p (B t) = true := by
        fin_cases t <;> simp [B, hphaseB _ _ hvl, hphaseB _ _ hvm, hphaseB _ _ hvn]
      simp [hfalse, htrue]
    have hAA : ∀ s t, s ≠ t → 2 ≤ d (A s) (A t) := by
      intro s t hst
      apply distance_two_of_phase_eq hp
      · have hsfalse : p (A s) = false := by
          fin_cases s <;> simp [A, hphaseA _ _ hui, hphaseA _ _ huj, hphaseA _ _ huk]
        have htfalse : p (A t) = false := by
          fin_cases t <;> simp [A, hphaseA _ _ hui, hphaseA _ _ huj, hphaseA _ _ huk]
        rw [hsfalse, htfalse]
      · exact hsepA (IA s) (IA t) (A s) (A t) (hAslot s) (hAslot t)
          (hIAinj.ne hst)
    have hBB : ∀ s t, s ≠ t → 2 ≤ d (B s) (B t) := by
      intro s t hst
      apply distance_two_of_phase_eq hp
      · have hstrue : p (B s) = true := by
          fin_cases s <;> simp [B, hphaseB _ _ hvl, hphaseB _ _ hvm, hphaseB _ _ hvn]
        have httrue : p (B t) = true := by
          fin_cases t <;> simp [B, hphaseB _ _ hvl, hphaseB _ _ hvm, hphaseB _ _ hvn]
        rw [hstrue, httrue]
      · exact hsepB (IB s) (IB t) (B s) (B t) (hBslot s) (hBslot t)
          (hIBinj.ne hst)
    have hAB : ∀ s t, s ≠ t → 2 ≤ d (A s) (B t) := by
      intro s t hst
      fin_cases s <;> fin_cases t <;> simp [A, B] at hst ⊢ <;> omega
    have hBA : ∀ s t, s ≠ t → 2 ≤ d (B s) (A t) := by
      intro s t hst
      rw [hs]
      exact hAB t s (Ne.symm hst)
    have hprice := hx.induced_price_of_large_cut d hs hd ht A B (by decide) b₀ hlarge
      hpair hAA hAB hBA hBB
    exact (not_lt_of_ge hprice) hthree

#print axioms SubtourFeasible.square_rules

end
end FractionalCuts
