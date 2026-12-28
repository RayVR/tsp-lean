import SquareSwitch.Factors
import PartitionCharge

/-!
# Components at a price level

Count every component if there is more than one.
Each exit contributes its weight to at most two components.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired

variable {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {f h : V → V} {X Y P : Finset E}

/-- The cut condition for a factor. -/
def Width [Fintype V] (g : E → V × V) (n : ℕ) (X : Finset E) : Prop :=
  ∀ U : Finset V, U.Nonempty → U ≠ univ →
    (∀ e ∈ X, (g e).1 ∈ U ↔ (g e).2 ∈ U) → n ≤ (border g U).card

def count (d : ℕ) := if d = 0 then 0 else d+1

def changes (g : E → V × V) (f : V → V) := univ.filter fun e => f (g e).1 ≠ f (g e).2

variable [Fintype V]

/-- The labels separate every pair of distinct components. -/
structure Labels (g : E → V × V) (X P : Finset E) (f : V → V) : Prop where
  flat : ∀ e, e ∈ X ∨ e ∉ P → f (g e).1 = f (g e).2
  exact_rank : (univ.image f).card - 1 = repairRank g X P

theorem labels [Nonempty V] (hc : Connected g univ) (X P : Finset E) :
    ∃ f, Labels g X P f := by
  obtain ⟨f,h,k⟩ := repair_rank_labels hc X P
  exact ⟨f,h,k⟩

theorem Labels.paid (hf : Labels g X P f) : changes g f ⊆ P \ X := by
  intro e he
  have : ¬ (e ∈ X ∨ e ∉ P) := fun h => (mem_filter.mp he).2 (hf.flat e h)
  rw [mem_sdiff]
  tauto

/-- Every cut missed by the row must have weight at least twice the rate. -/
def Wide (g : E → V × V) (w : E → ℕ) (c : ℕ) (X : Finset E) : Prop :=
  ∀ U : Finset V, U.Nonempty → U ≠ univ →
    (∀ e ∈ X, (g e).1 ∈ U ↔ (g e).2 ∈ U) → 2*c ≤ ∑ e ∈ border g U, w e

variable {w : E → ℕ} {c : ℕ}

omit [DecidableEq E] in
private theorem copies (w : E → ℕ) (p : E → Prop) [DecidablePred p] :
    (univ.filter (fun x : Σ e, Fin (w e) => p x.1)).card = ∑ e ∈ univ.filter p, w e := by
  rw [card_filter,sum_filter]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : p e <;> simp [h]

theorem Labels.lower (hf : Labels g X P f) (hc : Wide g w c X) :
    c * count (repairRank g X P) ≤ ∑ e ∈ changes g f, w e := by
  rw [← hf.exact_rank,count]
  split
  · simp
  next h =>
    have hw := partition_edges (fun x : Σ e, Fin (w e) => g x.1) f (2*c) (fun _ => 0) (by
      intro j hj ho
      obtain ⟨u,_,hu⟩ := mem_image.mp hj
      obtain ⟨z,hz⟩ := ho
      let U := univ.filter fun v => f v = j
      have hne : U.Nonempty := ⟨u,by simp [U,hu]⟩
      have hnu : U ≠ univ := fun h => hz (mem_filter.mp (show z ∈ U by rw [h]; simp)).2
      have he := hc U hne hnu (fun e he => by simp [U,hf.flat e (.inl he)])
      have heq : border g U =
          univ.filter fun e => decide (f (g e).1 = j) ≠ decide (f (g e).2 = j) := by
        ext e
        by_cases h₁ : f (g e).1 = j <;> by_cases h₂ : f (g e).2 = j <;>
          simp [border,U,h₁,h₂]
      rw [heq] at he
      rw [copies w (fun e => decide (f (g e).1 = j) ≠ decide (f (g e).2 = j))]
      exact he.trans (Nat.le_add_right _ _)) (by omega)
    rw [copies w (fun e => f (g e).1 ≠ f (g e).2),sum_const_zero,add_zero,mul_assoc] at hw
    rw [Nat.sub_add_cancel (by omega)]
    exact le_of_mul_le_mul_left hw (by decide : 0 < 2)

theorem Labels.bound (hf : Labels g X P f) (hc : Wide g w c X) :
    c * count (repairRank g X P) ≤ ∑ e ∈ P \ X, w e :=
  (hf.lower hc).trans (sum_le_sum_of_subset hf.paid)

theorem base [Nonempty V] (hg : Connected g univ) (x : E → Bool)
    (h : ∀ b, Wide g w c (color x b)) (P : Finset E) :
    c * count (∑ b, repairRank g (color x b) P) ≤ ∑ e ∈ P, w e := by
  choose f hf using fun b => labels hg (color x b) P
  have h₁ := (hf true).bound (h true)
  have h₂ := (hf false).bound (h false)
  have ha : P \ color x true = P.filter fun e => x e = false := by ext; simp [color]
  have hb : P \ color x false = P.filter fun e => ¬ x e = false := by ext; simp [color]
  have he := add_le_add h₁ h₂
  rw [ha,hb,sum_filter_add_sum_filter_not,← mul_add] at he
  rw [Fintype.sum_bool]
  refine (Nat.mul_le_mul_left _ ?_).trans he
  unfold count
  split_ifs <;> omega

/-- If a change of row only merges components, and one old separation
disappears, the rank decreases strictly. -/
theorem Labels.decrease (hf : Labels g X P f) (hh : Labels g Y P h)
    (hc : Connected g univ) (he : ∀ e ∈ X, h (g e).1 = h (g e).2)
    {e : E} (hn : f (g e).1 ≠ f (g e).2) (hy : h (g e).1 = h (g e).2) :
    repairRank g Y P < repairRank g X P := by
  let u (v : V) := (f v,h v)
  let S := univ.image u
  have hu : S.card - 1 ≤ repairRank g X P := by
    refine labels_le_repair_rank (s := X) (P := P) hc u fun a ha => Prod.ext (hf.flat a ha) ?_
    exact ha.elim (he a) (fun h => hh.flat a (.inr h))
  have hne : ¬ Set.InjOn Prod.snd (S : Set (V × V)) := by
    intro hi
    exact hn (congrArg Prod.fst (hi (show u (g e).1 ∈ S from mem_image_of_mem _ (mem_univ _))
      (show u (g e).2 ∈ S from mem_image_of_mem _ (mem_univ _)) hy))
  have hlt : (S.image Prod.snd).card < S.card :=
    lt_of_le_of_ne card_image_le (fun h => hne (card_image_iff.mp h))
  have hh' : S.image Prod.snd = univ.image h := by rw [show S = univ.image u from rfl,image_image]; rfl
  have hpos := card_pos.mpr (show (univ.image h).Nonempty from
    ⟨h (g e).1,mem_image_of_mem _ (mem_univ _)⟩)
  rw [hh'] at hlt
  rw [← hh.exact_rank]
  omega

end
end RailBridge.SquareSwitch
