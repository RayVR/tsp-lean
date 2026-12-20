import LinkCore

/-!
# Port permutations

A permutation of `Port` permutes the 3 complementary pair types.
A permutation of the ports preserves the two price inequalities.
-/

namespace RailBridge.TwoPort
open Finset

private def pairIdx (u v : Port) : Fin 3 :=
  match xor u.1 v.1, xor u.2 v.2 with
  | false, true => 0
  | true, false => 1
  | true, true => 2
  | false, false => 0

private lemma pairIdx_inj {u v₁ v₂ : Port} (h₁ : u ≠ v₁) (h₂ : u ≠ v₂)
    (heq : pairIdx u v₁ = pairIdx u v₂) : v₁ = v₂ := by
  revert u v₁ v₂
  decide

private lemma mate_ne_origin (i : Fin 3) : (false, false) ≠ mate i := by
  revert i
  decide

private lemma mate_inj : Function.Injective mate := by
  intro i j h
  revert i j
  decide

private lemma pair_same {u v : Port} (huv : u ≠ v)
    (h0 : u = (false, false) ∨ v = (false, false)) :
    (u = (false, false) ∧ v = mate (pairIdx u v)) ∨
      (u = mate (pairIdx u v) ∧ v = (false, false)) := by
  revert u v
  decide

private noncomputable def permOf (π : Equiv.Perm Port) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun i => pairIdx (π (false, false)) (π (mate i))) <|
    Finite.injective_iff_bijective.mp fun i j h =>
      mate_inj <| π.injective <|
        pairIdx_inj (π.injective.ne (mate_ne_origin i)) (π.injective.ne (mate_ne_origin j)) h

private lemma sum_port_add_pair {V : Type} (f : V → ZMod 2) (a : Port → V)
    {u v : Port} (huv : u ≠ v) (hu : u ≠ (false, false)) (hv : v ≠ (false, false)) :
    (∑ p : Port, f (a p)) + (f (a (false, false)) + f (a (mate (pairIdx u v)))) =
      f (a u) + f (a v) := by
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;>
    try (simp at huv hu hv; done)
  all_goals
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, pairIdx, mate, Bool.bne_false,
      Bool.bne_true, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
    ring_nf
    simp [mul_two, CharTwo.add_self_eq_zero, add_comm]

variable {V E : Type} [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Port → V} {B : Finset E}

omit [DecidableEq E] in
private lemma total_relabel
    (htot : ∀ f : V → ZMod 2, (∑ e, (f (g e).1 + f (g e).2)) = ∑ p, f (a p))
    (π : Equiv.Perm Port) (f : V → ZMod 2) :
    (∑ e, (f (g e).1 + f (g e).2)) = ∑ p, f ((a ∘ π) p) :=
  (htot f).trans (Equiv.sum_comp π (fun p => f (a p))).symm

private lemma Response.relabel_pair
    (htot : ∀ f : V → ZMod 2, (∑ e, (f (g e).1 + f (g e).2)) = ∑ p, f (a p))
    {u v : Port} (huv : u ≠ v) {S H : Finset E}
    (h : Response g (ends a (pairIdx u v)) false S H) :
    Response g (fun b => if b then a v else a u) false
      (if u = (false, false) ∨ v = (false, false) then S else Sᶜ) H := by
  by_cases h0 : u = (false, false) ∨ v = (false, false)
  · simp only [h0, ↓reduceIte]
    refine ⟨h.red, h.blue, fun f => ?_⟩
    rw [h.parity f]
    simp only [Bool.false_eq_true, ↓reduceIte, ends]
    rcases pair_same huv h0 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact congrArg₂ (· + ·) (congrArg (f ∘ a) hu.symm) (congrArg (f ∘ a) hv.symm)
    · rw [add_comm (f (a u))]
      exact congrArg₂ (· + ·) (congrArg (f ∘ a) hv.symm) (congrArg (f ∘ a) hu.symm)
  · simp only [h0, ↓reduceIte]
    push_neg at h0
    refine ⟨h.blue, by simpa [compl_compl] using h.red, fun f => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsum := sum_add_sum_compl S (fun e => f (g e).1 + f (g e).2)
    rw [htot f, h.parity f] at hsum
    simp only [Bool.false_eq_true, ↓reduceIte, ends] at hsum
    have hc : (∑ e ∈ Sᶜ, (f (g e).1 + f (g e).2)) =
        (∑ p : Port, f (a p)) + (f (a (false, false)) + f (a (mate (pairIdx u v)))) := by
      rw [← hsum, add_comm (f (a (false, false)) + f (a (mate (pairIdx u v)))), add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
    rw [hc, sum_port_add_pair f a huv h0.1 h0.2]

/-- Apply a permutation of `Port` to a `FourPort` shore. -/
theorem FourPort.relabel (hg : FourPort g a B) (π : Equiv.Perm Port) :
    FourPort g (a ∘ π) B := by
  refine ⟨total_relabel hg.total π, fun w hw => ?_⟩
  obtain ⟨S, H, hresp, hprice⟩ := hg.price w hw
  let σ := permOf π
  refine ⟨fun i => if π (false, false) = (false, false) ∨ π (mate i) = (false, false)
      then S (σ i) else (S (σ i))ᶜ, fun i => H (σ i), ?_, ?_⟩
  · intro i
    exact Response.relabel_pair hg.total (π.injective.ne (mate_ne_origin i)) (hresp (σ i))
  · simpa only [Equiv.sum_comp σ (fun j => ∑ e ∈ H j, w e)] using hprice

/-- Apply a permutation of `Port` to a `Flexible` shore. -/
theorem Flexible.relabel (hg : Flexible g a B) (π : Equiv.Perm Port) :
    Flexible g (a ∘ π) B := by
  refine ⟨total_relabel hg.total π, fun w hw k => ?_⟩
  let σ := permOf π
  obtain ⟨j, S, H, T, J, hjk, hresp, heven, hprice⟩ := hg.price w hw (σ k)
  let i := σ.symm j
  have hσi : pairIdx (π (false, false)) (π (mate i)) = j := Equiv.apply_symm_apply σ j
  refine ⟨i, if π (false, false) = (false, false) ∨ π (mate i) = (false, false) then S else Sᶜ,
    H, T, J, ?_, ?_, ?_, hprice⟩
  · intro hik
    exact hjk (by rw [← hik]; exact hσi.symm)
  · exact Response.relabel_pair hg.total (π.injective.ne (mate_ne_origin i)) (hσi.symm ▸ hresp)
  · exact ⟨heven.red, heven.blue, fun f => by simpa using heven.parity f⟩

#print axioms FourPort.relabel
#print axioms Flexible.relabel

end RailBridge.TwoPort
