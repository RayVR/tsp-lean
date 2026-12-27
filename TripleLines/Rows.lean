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

omit [Fintype V] in
private theorem missed_row (j : Fin 3) (hrow : ∀ b, EvenState g (color (p j) b))
    (f : V → Bool) (h : boundary g f < 4) :
    ∃ b, ∀ e ∈ color (p j) b, f (g e).1 = f (g e).2 := by
  let w e := jump (f (g e).1) (f (g e).2)
  by_contra! hex
  have hc (b : Bool) : 2 ≤ ∑ e ∈ color (p j) b, w e := by
    obtain ⟨a,ha,hne⟩ := hex b
    have h1 : 1 ≤ ∑ e ∈ color (p j) b, w e := by
      have hwa : w a = 1 := by simp [w,jump,hne]
      exact hwa.symm.le.trans (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) ha)
    have hz := Paired.boundary_cast_two (g := g) (color (p j) b) f
    have he : ((∑ e ∈ color (p j) b, w e : ℕ) : ZMod 2) = 0 := by
      rw [← sum_coe_sort]
      exact hz.trans (hrow b (fun v => (f v).toNat))
    have h2 : (∑ e ∈ color (p j) b, w e) ≠ 1 := by
      intro h'
      simp [h'] at he
    omega
  have hs : (∑ e ∈ color (p j) true, w e) + (∑ e ∈ color (p j) false, w e) =
      boundary g f := by
    simp only [color,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    cases hi : p j e <;> simp [w]
  have := hc true
  have := hc false
  omega

theorem SixRows.cuts (ht : SixRows g p) (f : V → Bool) (hf : PathSubtour.Nonconstant f) :
    4 ≤ boundary g f := by
  by_contra! h
  obtain ⟨b,hb⟩ := missed_row 0 (ht.even 0) f h
  obtain ⟨e,he,hn⟩ := Spare.meets ht.budget (0,b) f hf (by omega)
  exact hn (hb e he)

/-- Even without a reserve, the repair inequality forces minimum cut four. -/
theorem budget_cuts (he : ∀ j b, EvenState g (color (p j) b))
    (ht : ∀ (P : Finset E) (t : Fin 3 × Bool → V → Bool),
      (∀ i e, e ∈ color (p i.1) i.2 ∨ e ∉ P → t i (g e).1 = t i (g e).2) →
      2 * (∑ i, deficit (t i)) ≤ P.card)
    (f : V → Bool) (hf : PathSubtour.Nonconstant f) : 4 ≤ boundary g f := by
  by_contra! h
  choose b hb using fun j => missed_row j (he j) f h
  let P := univ.filter fun e => f (g e).1 ≠ f (g e).2
  let t (i : Fin 3 × Bool) := if i.2 = b i.1 then f else fun _ => false
  have hc : P.card = boundary g f := by simp [P,card_filter,boundary,jump]
  have hcost := ht P t (by
    rintro ⟨j,d⟩ e he
    by_cases hd : d = b j
    · subst d
      simp only [t,if_true]
      rcases he with he|he
      · exact hb _ _ he
      simpa [P] using he
    simp [t,hd])
  obtain ⟨u,v,huv⟩ := hf
  have hl : 1 < (univ.image f).card :=
    one_lt_card.mpr ⟨f u,mem_image_of_mem _ (mem_univ _),
      f v,mem_image_of_mem _ (mem_univ _),huv⟩
  have hu (j) : 1 ≤ ∑ d, deficit (t (j,d)) := by
    have hh : 1 ≤ deficit (t (j,b j)) := by simp only [t,if_true,deficit]; omega
    exact hh.trans (single_le_sum (f := fun d => deficit (t (j,d)))
      (fun _ _ => Nat.zero_le _) (mem_univ _))
  have hh := sum_le_sum (s := univ) (fun j _ => hu j)
  rw [Fintype.sum_prod_type] at hcost
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  omega

#print axioms budget_cuts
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
