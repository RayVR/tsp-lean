import IndependentTriple

/-!
# Two classes on each cut

For two edge bits and their sum, the six classes are the six pairs of symbols.
Two different symbols on a cut meet five of the six classes.
-/

namespace RailBridge

open Finset
noncomputable section
variable {V E I : Type} [DecidableEq E] [Fintype I] {g : E → V × V}

theorem Separates.pair_connected {S : I → Finset E}
    (hs : Separates g S (fun (_ : Unit) _ => (1 : ZMod 2)))
    {i j : I} (hne : i ≠ j) : Connected g (S i ∪ S j) := by
  classical
  intro b hb u v
  let p : V → ZMod 2 := fun w => if b w then 1 else 0
  let f (k : I) (w : V) := (if k = i then p w else 0) - (if k = j then p w else 0)
  have hf (k) (e) (he : e ∈ S k) : f k (g e).1 = f k (g e).2 := by
    by_cases hi : k = i
    · subst k
      simp [f, p, hb e (mem_union_left _ he)]
    by_cases hj : k = j
    · subst k
      simp [f, p, hb e (mem_union_right _ he)]
    simp [f, hi, hj]
  have hp : p u = p v := by
    simpa [f, hne] using hs f hf (by intros; simp [f, sum_sub_distrib]) i u v
  cases hu : b u <;> cases hv : b v <;> simp_all [p]

namespace Paired

variable [Fintype E] {X : Fin 3 → E → Bool}

/-- Each cut has two different symbols if and only if each union of two classes is connected. -/
theorem pair_connected_iff (hx : ∀ e, X 2 e = (X 0 e ^^ X 1 e)) :
    (∀ i j : Fin 3 × Bool, i ≠ j →
      Connected g (color (X i.1) i.2 ∪ color (X j.1) j.2)) ↔
    (∀ f : V → Bool, PathSubtour.Nonconstant f →
      ∃ e d, f (g e).1 ≠ f (g e).2 ∧ f (g d).1 ≠ f (g d).2 ∧
        (X 0 e ≠ X 0 d ∨ X 1 e ≠ X 1 d)) := by
  constructor
  · intro hc f hf
    obtain ⟨u,v,huv⟩ := hf
    have find (a b : Bool) :
        ∃ e, f (g e).1 ≠ f (g e).2 ∧ (X 0 e = a ∨ X 1 e = b) := by
      by_contra! h
      apply huv
      refine hc (0,a) (1,b) (by simp) f ?_ u v
      intro e he
      by_contra hn
      have hh := h e hn
      simp [color, hh] at he
    obtain ⟨e, he, _⟩ := find false false
    obtain ⟨d, hd, h⟩ := find (!X 0 e) (!X 1 e)
    refine ⟨e, d, he, hd, ?_⟩
    rcases h with h | h
    · exact .inl (by simp [h])
    · exact .inr (by simp [h])
  · rintro h ⟨i,a⟩ ⟨j,b⟩ hne f hf u v
    by_contra huv
    obtain ⟨e,d,he,hd,hed⟩ := h f ⟨u,v,huv⟩
    have avoids (k : E) (hk : f (g k).1 ≠ f (g k).2) : X i k ≠ a ∧ X j k ≠ b := by
      exact ⟨fun ha => hk (hf k (mem_union_left _ (by simp [color,ha]))),
        fun hb => hk (hf k (mem_union_right _ (by simp [color,hb])))⟩
    have ha := avoids e he
    have hb := avoids d hd
    have same : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b := by decide
    have hij := xor_unique_agreement hx hed (same _ _ _ ha.1 hb.1) (same _ _ _ ha.2 hb.2)
    subst j
    exact hne (Prod.ext rfl (same _ _ _ (Ne.symm ha.1) (Ne.symm ha.2)))

#print axioms pair_connected_iff
#print axioms Separates.pair_connected

end Paired
end
end RailBridge
