import TripleLines.Budget
import Prescribed.SmallCuts
import EulerBasis

/-!
# Three complementary pairs with four spare edges
-/

namespace RailBridge.PairRank
open Finset Paired Uniform
noncomputable section

section

variable {V E : Type} [Fintype V] [Fintype E]
    {g : E → V × V} {p : Fin 3 → E → Bool}

/-- Each of three binary choices gives a complementary pair of even edge sets.
The three choices need no common proper coloring. -/
structure SixRows (g : E → V × V) (p : Fin 3 → E → Bool) : Prop where
  even : ∀ i b, EvenState g (color (p i) b)
  budget : Spare g p

theorem Reserve.rows [DecidableEq V] [DecidableEq E] {k : E → Fin 4} (ht : Reserve g k)
    (hg : Quartic g) (hp : Proper g k) : SixRows g (cut k) :=
  ⟨fun i b => even_color (hp.parity i) hg b,ht⟩

theorem Spare.meets (ht : Spare g p) (i : Fin 3 × Bool)
    (f : V → Bool) (hf : PathSubtour.Nonconstant f) (h : boundary g f < 6) :
    ∃ e ∈ color (p i.1) i.2, f (g e).1 ≠ f (g e).2 := by
  by_contra! he
  let P := univ.filter fun e => f (g e).1 ≠ f (g e).2
  let F (j : Fin 3 × Bool) := if j = i then f else fun _ => false
  have hc : P.card = boundary g f := by
    simp [P,card_filter,boundary,jump]
  have hF : 1 ≤ deficit (F i) := by
    obtain ⟨u,v,huv⟩ := hf
    have hl : 1 < (univ.image f).card :=
      one_lt_card.mpr ⟨f u,mem_image_of_mem _ (mem_univ _),
        f v,mem_image_of_mem _ (mem_univ _),huv⟩
    simp only [F,if_true,deficit]
    omega
  have hu := single_le_sum (f := fun j => deficit (F j)) (fun _ _ => Nat.zero_le _)
    (mem_univ i)
  dsimp only at hu
  have hb := ht P F (by
    intro j e hj
    by_cases hji : j = i
    · subst j
      simp only [F,if_true]
      rcases hj with h'|h'
      · exact he e h'
      simpa [P] using h'
    simp [F,hji])
  omega

theorem SixRows.cuts (ht : SixRows g p) (f : V → Bool) (hf : PathSubtour.Nonconstant f) :
    4 ≤ boundary g f := by
  by_contra! h
  let w e := jump (f (g e).1) (f (g e).2)
  have hc (b : Bool) : 2 ≤ ∑ e ∈ color (p 0) b, w e := by
    obtain ⟨a,ha,hne⟩ := Spare.meets ht.budget (0,b) f hf (by omega)
    have h1 : 1 ≤ ∑ e ∈ color (p 0) b, w e := by
      have hwa : w a = 1 := by simp [w,jump,hne]
      exact hwa.symm.le.trans (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) ha)
    have hz := Paired.boundary_cast_two (g := g) (color (p 0) b) f
    have he : ((∑ e ∈ color (p 0) b, w e : ℕ) : ZMod 2) = 0 := by
      rw [← sum_coe_sort]
      exact hz.trans (ht.even 0 b (fun v => (f v).toNat))
    have h2 : (∑ e ∈ color (p 0) b, w e) ≠ 1 := by
      intro h'
      simp [h'] at he
    omega
  have hs : (∑ e ∈ color (p 0) true, w e) + (∑ e ∈ color (p 0) false, w e) =
      boundary g f := by
    simp only [color,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    cases hi : p 0 e <;> simp [w]
  have := hc true
  have := hc false
  omega

#print axioms SixRows.cuts

end

/-! ## Edge names and directions do not affect the reserve -/

section

variable {V E : Type} [Fintype V] [Fintype E]
    {g : E → V × V} {p : Fin 3 → E → Bool}
variable {F : Type} [Fintype F]

/-- Number the chosen edges last. No vertex or color changes. -/
theorem SixRows.reindex (ht : SixRows g p) (ρ : F ≃ E) :
    SixRows (g ∘ ρ) (fun j => p j ∘ ρ) := by
  classical
  constructor
  · intro j b q
    have hc := ht.even j b q
    rw [color,sum_filter,← Equiv.sum_comp ρ] at hc
    simpa only [color,sum_filter,Function.comp_apply] using hc
  intro Y _ P f hf
  have h := ht.budget (P.map ρ.toEmbedding) f (by
    intro i e he
    obtain ⟨a,rfl⟩ := ρ.surjective e
    apply hf i a
    simpa [color] using he)
  simpa only [card_map] using h

theorem SixRows.orient (ht : SixRows g p) (x : E → Bool) :
    SixRows (fun e => if x e then (g e).swap else g e) p := by
  constructor
  · intro j b q
    refine Eq.trans (sum_congr rfl (fun e _ => ?_)) (ht.even j b q)
    cases h : x e <;> simp [h,add_comm]
  intro Y _ P f hf
  apply ht.budget P
  intro i e he
  have h := hf i e he
  cases hx : x e <;> simp [hx,eq_comm] at h ⊢ <;> assumption

#print axioms SixRows.reindex
#print axioms SixRows.orient

end

end
end RailBridge.PairRank
