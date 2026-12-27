import SixBlocks.ThreeExits

/-!
# Different colors on outgoing links

Give two of the three connected sets opposite colors. Use the third
for parity. The three cyclic orders test each pair of sets.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {a : V × Hub ≃ E × Bool} {g : E → V × V}

omit [DecidableEq V] in
theorem cyclic_sets (heven : EvenState g univ)
    (W : Fin 3 → Finset E) (hw : ∀ i, Connected g (W i))
    (hu : ∀ e, (∑ j, if e ∈ W j then 1 else 0 : ℕ) ≤ 1) :
    ∃ x : Fin 3 → E → Bool, (∀ i b, Connected g (color (x i) b) ∧ EvenState g (color (x i) b)) ∧
      (∀ i, ∀ e ∈ W i, x i e = true) ∧ (∀ i, ∀ e ∈ W (i+1), x i e = false) := by
  have h (i : Fin 3) : ∃ S : Finset E, W i ⊆ S ∧ W (i+1) ⊆ Sᶜ ∧
      Connected g S ∧ EvenState g S ∧ Connected g Sᶜ ∧ EvenState g Sᶜ := by
    have hsum (e) : (∑ j, if e ∈ W (i+j) then 1 else 0 : ℕ) =
        ∑ j, if e ∈ W j then 1 else 0 :=
      Equiv.sum_comp (Equiv.addLeft i) (fun j => if e ∈ W j then 1 else 0)
    simpa only [add_zero] using spare_parity heven (fun j => W (i+j))
      (fun j => hw (i+j)) (fun e => (hsum e).le.trans (hu e))
  choose S h₀ h₁ h₂ h₃ h₄ h₅ using h
  let x (i : Fin 3) (e) := decide (e ∈ S i)
  refine ⟨x,?_,?_,?_⟩
  · intro i b
    cases b
    · rw [show color (x i) false = (S i)ᶜ by ext; simp [color,x]]
      exact ⟨h₄ i,h₅ i⟩
    rw [show color (x i) true = S i by ext; simp [color,x]]
    exact ⟨h₂ i,h₃ i⟩
  · exact fun i e he => decide_eq_true (h₀ i he)
  exact fun i e he => decide_eq_false (mem_compl.mp (h₁ i he))

omit [DecidableEq V] in
theorem separate_sets (heven : EvenState g univ)
    (W : Fin 3 → Finset E) (hw : ∀ i, Connected g (W i))
    (hu : ∀ e, (∑ j, if e ∈ W j then 1 else 0 : ℕ) ≤ 1) :
    ∃ x : Fin 3 → E → Bool, (∀ i b, Connected g (color (x i) b) ∧ EvenState g (color (x i) b)) ∧
      ∀ i j, i ≠ j → ∀ e ∈ W i, ∀ f ∈ W j, ∃ t, x t e ≠ x t f := by
  obtain ⟨x,hx,h₀,h₁⟩ := cyclic_sets heven W hw hu
  refine ⟨x,hx,?_⟩
  intro i j hij e he f hf
  have hh (k : Fin 3) (u) (hu : u ∈ W k) (v) (hv : v ∈ W (k+1)) : x k u ≠ x k v := by
    simp [h₀ k u hu,h₁ k v hv]
  have hrot : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ i = j + 1 := by decide
  rcases hrot i j hij with rfl|rfl
  · exact ⟨_,hh _ _ he _ hf⟩
  exact ⟨_,(hh _ _ hf _ he).symm⟩

private def twice (j : Fin 6) : Fin 3 := ⟨j.val % 3,Nat.mod_lt _ (by decide)⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem twice_diff {x : Fin 3 → E → Bool} {e f}
    (h : ∃ i, x i e ≠ x i f) :
    (univ.filter fun j : Fin 6 => x (twice j) e = x (twice j) f).card ≤ 4 := by
  obtain ⟨i,hi⟩ := h
  have h4 : ∀ i : Fin 3, (univ.filter fun j => twice j ≠ i).card ≤ 4 := by decide
  refine le_trans (card_le_card ?_) (h4 i)
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,fun he => hi (he ▸ (mem_filter.mp hj).2)⟩

theorem separate_exits [Nontrivial V] (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (ho : ∀ v, (univ.filter fun e => (baseSix a e).1 = v).card = 3)
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) :
    ∃ p : Fin 6 → E → Bool, (∀ j b, Connected (baseSix a) (color (p j) b) ∧
      EvenState (baseSix a) (color (p j) b)) ∧
      (∀ i j, ∃ b, (color (atPorts a (p j) i) b).card = 2) ∧
      ∀ e f, e ≠ f → (baseSix a e).1 = (baseSix a f).1 →
        (univ.filter fun j => p j e = p j f).card ≤ 4 := by
  obtain ⟨W,hW,hu,hs⟩ := outgoing_sets ho (three_exits ho h6)
  obtain ⟨x,hx,hsep⟩ := separate_sets (quotient_even _) W hW hu
  refine ⟨fun j => x (twice j),fun j => hx (twice j),
    fun i j => two_ports hd (hx (twice j)) i,?_⟩
  intro e f hne hef
  obtain ⟨i,j,hij,he,hf⟩ := hs e f hne hef
  exact twice_diff (hsep i j hij e he f hf)

#print axioms cyclic_sets
#print axioms separate_sets
#print axioms separate_exits

end
end RailBridge.SixBlock
