import ResidueChain
import FirstReal

/-!
# The filtration by price

At each threshold, identify cities that a pair of that price or less must join.
The labels give one bound on the price of a connection for every graph with
zero label sums on its components.
-/

namespace RailBridge.Residues
open Finset
noncomputable section

open FractionalCuts
variable {V : Type} {c : V → V → ℝ} {h : ℕ}

private def links (c : V → V → ℝ) (t : ℝ) : Setoid V where
  r u v := ∀ g : V → V, (∀ i j, c i j ≤ t → g i = g j) → g u = g v
  iseqv := ⟨fun _ _ _ => rfl,fun he g hg => (he g hg).symm,
    fun he hf g hg => (he g hg).trans (hf g hg)⟩

/-- A representative of the component of v at price t. -/
def level (c : V → V → ℝ) (t : ℝ) (v : V) : V :=
  (Quotient.mk (links c t) v).out

theorem level_eq {t : ℝ} {u v : V} (h : c u v ≤ t) : level c t u = level c t v := by
  have he : Quotient.mk (links c t) u = Quotient.mk (links c t) v :=
    Quotient.sound (show (links c t).r u v from fun _ hg => hg u v h)
  exact congrArg Quotient.out he

theorem respects_level {t : ℝ} {g : V → V} (hg : ∀ i j, c i j ≤ t → g i = g j) :
    Respects g (level c t) := by
  intro v
  have he : (links c t).r (level c t v) v :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (links c t) v))
  exact he g hg

theorem level_mono (c : V → V → ℝ) {s t : ℝ} (hst : s ≤ t) :
    Respects (level c t) (level c s) :=
  respects_level fun _ _ h => level_eq (h.trans hst)

variable [Fintype V] [DecidableEq V] [Nonempty V]

/-- These labels only depend on the chain of cheap components. -/
theorem level_labels (c : V → V → ℝ) (hh : 1 < h) :
    ∃ d : V → Label h, (∑ v, d v) = 0 ∧ ∀ t : ℝ, ShortAt h (level c t) d := by
  classical
  let F := univ.filter fun p : V → V => ∃ t : ℝ, level c t = p
  have hf : Nested F := by
    intro p hp q hq
    obtain ⟨s,rfl⟩ := (mem_filter.mp hp).2
    obtain ⟨t,rfl⟩ := (mem_filter.mp hq).2
    exact (le_total t s).imp (level_mono c) (level_mono c)
  obtain ⟨d,hd,hs⟩ := nested_labels hh hf
  exact ⟨d,hd,fun t => hs _ (mem_filter.mpr ⟨mem_univ _,t,rfl⟩)⟩

omit [Nonempty V] in
private theorem label_count (g p : V → V) (hg : Respects g p) : count g ≤ count p := by
  have he : univ.image g = (univ.image p).image g := by
    rw [image_image]
    rw [show g ∘ p = g from funext hg]
  rw [count,he]
  exact card_image_le

omit [Nonempty V] in
private theorem level_cost {t : ℝ} {g : V → V} {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hg : ∀ i j, c i j ≤ t → g i = g j)
    (hm : h * (count g - 1) ≤ 2 * count (level c t)) :
    (h:ℝ) * ((count g - 1 : ℕ) : ℝ) ≤
      ∑ e ∈ univ.filter (fun e : V × V => t < c e.1 e.2), x e.1 e.2 := by
  by_cases hp : 1 < count (level c t)
  · have he := subtour_class_weight hx (univ.filter fun e : V × V => t < c e.1 e.2)
      (level c t) (fun e he => level_eq (by simpa using he)) hp
    rw [← sum_div] at he
    have hc : (h:ℝ) * ((count g - 1 : ℕ) : ℝ) ≤ 2 * (count (level c t) : ℝ) := by exact_mod_cast hm
    unfold count at hc ⊢
    linarith
  have hle := label_count g _ (respects_level hg)
  rw [show count g - 1 = 0 by omega,Nat.cast_zero,mul_zero]
  exact sum_nonneg (fun _ _ => hx.nonneg _ _)

/-- The connection can use at most 2/h times the cost of each feasible subtour point. -/
theorem connection (hh : 1 < h) (hn : ∀ i j, 0 ≤ c i j) {d : V → Label h}
    (hs : ∀ t : ℝ, ShortAt h (level c t) d) (S : Finset (V × V))
    (hS : ∀ g : V → V, (∀ e ∈ S, g e.1 = g e.2) → mass g d = 0)
    {x : V → V → ℝ} (hx : SubtourFeasible x) :
    ∃ F, Connected id (S ∪ F) ∧ (h:ℝ) * (∑ e ∈ F, c e.1 e.2) ≤ 2 * objective c x := by
  have hp (t : ℝ) (_ : 0 ≤ t) (P : Finset (V × V)) (he : P = univ.filter fun e => t < c e.1 e.2)
      (g : Unit → V → V) (hg : ∀ i e, e ∈ S ∨ e ∉ P → g i e.1 = g i e.2) :
      (∑ i, (h:ℝ) * ((#(univ.image (g i)) - 1 : ℕ) : ℝ)) ≤ ∑ e ∈ P, x e.1 e.2 := by
    subst P
    have ha (i j) (hij : c i j ≤ t) : g () i = g () j := hg () (i,j) (.inr (by simp [hij]))
    have hb := hS (g ()) fun e h => hg () e (.inl h)
    simpa only [Fintype.sum_unique,count] using level_cost hx ha ((hs t).bound hh (respects_level ha) hb)
  obtain ⟨F,hF,hcost⟩ := joint_fee_levels (ends := fun _ : Unit => id) (S := fun _ => S)
    (p := fun _ => (h:ℝ)) (b := fun e => x e.1 e.2) (fun _ => PricedForest.connected_id_univ)
    (fun _ => by positivity) (fun e => c e.1 e.2) (fun _ => hn _ _) hp
  rw [Fintype.sum_unique] at hcost
  refine ⟨F (),hF (),hcost.trans_eq ?_⟩
  rw [objective,Fintype.sum_prod_type,← mul_assoc]
  simp only [mul_comm (x _ _)]
  norm_num

#print axioms level_labels
#print axioms connection

end
end RailBridge.Residues
