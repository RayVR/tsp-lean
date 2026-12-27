import LinkPaths.Turns

/-!
# One repair on each path edge

The two copies of one order use different incident edges.
The variable bit on that edge has the same value in each copy.
Thus only one end can request the edge.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {V W A : Type} [DecidableEq V] [DecidableEq W] [Fintype A]
    {h : A → (V ⊕ W) × (V ⊕ W)} {z : A → Fin 3} {m : W → Fin 3} {p : Fin 6 → A → Bool}

def Turns.choice (M : Turns h z m) (w : W) (i : Fin 3) (hi : i ≠ m w) :
    Bool ≃ ↥(incidentClass h z w i) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_bool,Fintype.card_coe,M.degree,if_neg hi])

def Turns.repairs (M : Turns h z m) (p : Fin 6 → A → Bool) (j : Fin 6 × Bool) :
    Finset A := by
  classical
  exact univ.filter fun a => ∃ (w : W) (_ : Misses h p w j) (hi : (slot j.1).1 ≠ m w),
    (M.choice w _ hi (slot j.1).2).val = a

variable {w v : W} {a : A} {j k : Fin 6 × Bool}

theorem Turns.chosen (M : Turns h z m) (ha : a ∈ M.repairs p j) :
    ∃ w, Misses h p w j ∧ a ∈ star h (.inr w) ∧ z a = (slot j.1).1 ∧
      ∃ hi, (M.choice w (slot j.1).1 hi (slot j.1).2).val = a := by
  classical
  obtain ⟨w,hm,hi,rfl⟩ := (mem_filter.mp ha).2
  have hh := mem_filter.mp (M.choice w _ hi (slot j.1).2).property
  exact ⟨w,hm,hh.1,hh.2,hi,rfl⟩

theorem Turns.pays (M : Turns h z m)
    (fixed : ∀ w a, a ∈ star h (.inr w) → ∀ j, z a ≠ (slot j).1 →
      p j a = decide (z a = (slot j).1 + 1)) (hm : Misses h p w j) :
    ∃ a ∈ star h (.inr w), a ∈ M.repairs p j := by
  classical
  have hi := (M.absent fixed hm).1
  let a := M.choice w _ hi (slot j.1).2
  exact ⟨a.val,(mem_filter.mp a.property).1,
    mem_filter.mpr ⟨mem_univ _,w,hm,hi,rfl⟩⟩

/-- If two ends miss a row with the same bit, they omit the same
class. The hypothesis on adjacent cities then identifies them. -/
theorem Turns.one_end (M : Turns h z m)
    (fixed : ∀ w a, a ∈ star h (.inr w) → ∀ j, z a ≠ (slot j).1 →
      p j a = decide (z a = (slot j).1 + 1)) (hm : Misses h p w j)
    (hv : Misses h p v k)
    (hw : a ∈ star h (.inr w)) (hv' : a ∈ star h (.inr v))
    (hs : (slot j.1).1 = (slot k.1).1) (hb : j.2 = k.2) : w = v := by
  obtain ⟨hw1,hw2⟩ := M.absent fixed hm
  obtain ⟨hv1,hv2⟩ := M.absent fixed hv
  rw [hs] at hw1 hw2
  rw [hb] at hw2
  exact M.changes w v a hw hv' ((by decide +kernel :
    ∀ r s t : Fin 3, r ≠ s → r ≠ t →
      decide (s = r+1) = decide (t = r+1) → s = t) _ _ _ hw1 hv1 (hw2.trans hv2.symm))

#print axioms Turns.pays
#print axioms Turns.one_end

theorem Turns.once [DecidableEq A] (M : Turns h z m)
    (fixed : ∀ w a, a ∈ star h (.inr w) → ∀ j, z a ≠ (slot j).1 →
      p j a = decide (z a = (slot j).1 + 1))
    (same : ∀ w a, a ∈ star h (.inr w) → ∀ i j, (slot i).1 = (slot j).1 → p i a = p j a)
    (a : A) : copies (M.repairs p) a ≤ 1 := by
  classical
  rw [copies,← card_filter]
  apply card_le_one.mpr
  intro j hj k hk
  obtain ⟨w,hm,hw,hj',hi,he₁⟩ := M.chosen (mem_filter.mp hj).2
  obtain ⟨v,hn,hv,hk',hi',h'⟩ := M.chosen (mem_filter.mp hk).2
  have hs := hj'.symm.trans hk'
  have hb : j.2 = k.2 := by
    have hb' := hm _ hw
    rw [same w a hw _ _ hs] at hb'
    exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c) _ _ _ hb' (hn _ hv)
  refine Prod.ext (slot.injective (Prod.ext hs ?_)) hb
  have he := M.one_end fixed hm hn hw hv hs hb
  subst v
  have ht {r s : Fin 3} (h₁ : r ≠ m w) (h₂ : s ≠ m w) (u v : Bool) (he : r = s)
      (h' : (M.choice w r h₁ u).val = (M.choice w s h₂ v).val) : u = v := by
    subst s
    exact (M.choice w _ h₁).injective (Subtype.ext h')
  exact ht hi hi' _ _ hs (he₁.trans h'.symm)

#print axioms Turns.once

end
end RailBridge.SixBlock
