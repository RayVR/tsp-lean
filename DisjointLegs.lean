import ColorLegs
import ParityBudget

/-!
# Even legs

The symmetric difference of an even state and an even number of legs for each index is an even state.
-/

namespace RailBridge.Uniform

open Finset

private theorem even_nsmul_zmod2 {n : ℕ} (hn : Even n) (a : ZMod 2) :
    n • a = 0 := by
  obtain ⟨k, rfl⟩ := hn
  have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  rw [nsmul_eq_mul, Nat.cast_add, add_mul, ← two_mul, htwo, zero_mul]

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}
variable {J : Type} [Fintype J] [DecidableEq J] [Nontrivial J]
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype V] [DecidableEq V] [Nontrivial J] [DecidableEq I] in
theorem even_legs (L : I → J → Finset E) (o m : I → V)
    (ho : Odd (Fintype.card J))
    (hp : ∀ i j, ∀ f : V → ZMod 2,
      (∑ e ∈ L i j, (f (g e).1 + f (g e).2)) = f (o i) + f (m i))
    (hd : ∀ i j k, j ≠ k → Disjoint (L i j) (L i k))
    (hpack : ∀ i k, i ≠ k → Disjoint (univ.biUnion (L i)) (univ.biUnion (L k)))
    (Y : Finset E) (he : EvenState g Y) (σ : I → J) :
    EvenState g (symmDiff Y (univ.biUnion fun i => (univ.erase (σ i)).biUnion (L i))) := by
  intro f
  rw [RailBridge.sum_symmDiff, he f, zero_add]
  rw [Finset.sum_biUnion]
  · apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_biUnion]
    · rw [Finset.sum_congr rfl fun j _ => hp i j f, Finset.sum_const]
      apply even_nsmul_zmod2
      obtain ⟨k, hk⟩ := ho
      refine ⟨k, ?_⟩
      rw [card_erase_of_mem (mem_univ _), card_univ, hk]
      omega
    · intro j _ k _ hjk
      exact hd i j k hjk
  · intro i _ k _ hik
    exact (hpack i k hik).mono
      (biUnion_subset_biUnion_of_subset_left (L i) (subset_univ _))
      (biUnion_subset_biUnion_of_subset_left (L k) (subset_univ _))

#print axioms even_legs

end RailBridge.Uniform

/-!
## Parity at one star

A change on two of three disjoint legs preserves parity.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] [DecidableEq V] in
theorem step_even (C : Finset E) (o m : V) (L : Fin 3 → Finset E)
    (he : EvenState g C)
    (hp : ∀ j, ∀ f : V → ZMod 2,
      (∑ e ∈ L j, (f (g e).1 + f (g e).2)) = f o + f m)
    (hd : ∀ j k, j ≠ k → Disjoint (L j) (L k))
    (j : Fin 3) :
    EvenState g (symmDiff C ((univ.erase j).biUnion L)) := by
  simpa using even_legs (I := Unit) (fun _ => L) (fun _ => o) (fun _ => m)
    ⟨1, by simp⟩ (fun _ => hp) (fun _ => hd) (fun _ _ h => (h rfl).elim) C he (fun _ => j)

lemma step_compl (C S : Finset E) : (symmDiff C S)ᶜ = symmDiff Cᶜ S := by
  ext e
  simp only [mem_compl, mem_symmDiff]
  tauto

omit [Fintype V] [DecidableEq V] in
lemma step_even_compl (C : Finset E) (he : EvenState g univ) (hc : EvenState g C) :
    EvenState g Cᶜ := by
  intro f
  have h := sum_add_sum_compl C (fun e => f (g e).1 + f (g e).2)
  rw [hc f, zero_add] at h
  exact h.trans (he f)

#print axioms step_even
#print axioms step_compl
#print axioms step_even_compl

end RailBridge.Uniform

/-!
## Two connected even colors

Each center has an odd number of legs. The legs join the same two vertices for that center.
Different legs share no edge. At each center one color requires the connection.
That color selects the leg that retains its initial colors. All other legs change colors.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}
variable {J : Type} [Fintype J] [DecidableEq J] [Nontrivial J]
variable {I : Type} [Fintype I] [DecidableEq I]


theorem disjoint_legs (s : Finset I) (X B Y : Finset E) (o m : I → V) (a : I → J → E)
    (L : I → J → Finset E)
    (he : EvenState g univ) (hy : EvenState g Y) (ho : Odd (Fintype.card J))
    (hXY : X ⊆ Y) (hBY : B ⊆ Yᶜ)
    (hx : ∀ i, Disjoint X (univ.biUnion (L i)))
    (hb : ∀ i, Disjoint B (univ.biUnion (L i)))
    (hxo : ∀ i ∈ s, X ∩ border g {o i} = ∅)
    (hbo : ∀ i ∈ sᶜ, B ∩ border g {o i} = ∅)
    (hA : ∀ i ∈ s, ∀ j, a i j ∉ Y)
    (hB : ∀ i ∈ sᶜ, ∀ j, a i j ∉ Yᶜ)
    (hroot : ∀ i j, L i j ∩ border g {o i} = {a i j})
    (hsep : ∀ i k, i ≠ k → (univ.biUnion (L k)) ∩ border g {o i} = ∅)
    (hp : ∀ i j, ∀ f : V → ZMod 2,
      (∑ e ∈ L i j, (f (g e).1 + f (g e).2)) = f (o i) + f (m i))
    (hd : ∀ i j k, j ≠ k → Disjoint (L i j) (L i k))
    (hpack : ∀ i k, i ≠ k → Disjoint (univ.biUnion (L i)) (univ.biUnion (L k)))
    (hr : Connected g (X ∪ s.biUnion fun i => univ.image (a i)))
    (hc : Connected g (B ∪ sᶜ.biUnion fun i => univ.image (a i))) :
    ∃ Z, Connected g Z ∧ EvenState g Z ∧ Connected g Zᶜ ∧ EvenState g Zᶜ := by
  obtain ⟨τ, ht⟩ := color_legs s X Y o m a L hXY hx hxo hA hroot hsep hp hd hpack hr
  obtain ⟨ρ, hu⟩ := color_legs sᶜ B Yᶜ o m a L hBY hb hbo hB hroot hsep hp hd hpack hc
  let σ := fun i => if i ∈ s then τ i else ρ i
  let Z := symmDiff Y (univ.biUnion fun i => (univ.erase (σ i)).biUnion (L i))
  have hz : EvenState g Z := even_legs L o m ho hp hd hpack Y hy σ
  refine ⟨Z, ht σ (fun i hi => if_pos hi), hz, ?_, step_even_compl Z he hz⟩
  unfold Z
  rw [step_compl]
  exact hu σ (fun i hi => if_neg (mem_compl.mp hi))

#print axioms disjoint_legs

end RailBridge.Uniform
