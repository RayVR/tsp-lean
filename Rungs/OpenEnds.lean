import Rungs.Balance

/-!
# A matched pair at a specified opening
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}

theorem Core.connected_without (hg : Core g) (d : E) :
    Connected g ({d} : Finset E)ᶜ := by
  intro f hf i j
  by_contra hn
  have h := hg.cuts f ⟨i,j,hn⟩
  have he : boundary g f = jump (f (g d).1) (f (g d).2) := by
    apply Fintype.sum_eq_single d
    intro e he
    exact if_pos (hf e (by simp [he]))
  rw [he] at h
  unfold jump at h
  split at h <;> omega

private theorem disjoint_colors (u v a b : Bool) (he : u = false → v = false → a = b) :
    jump ((!u) && a) ((!v) && b) + jump ((!u) && !a) ((!v) && !b) = jump u v := by
  revert u v a b
  decide

omit [DecidableEq E] in
/-- At most four edges leave the two ends of the deleted edge.
Two components on the other side would need six. -/
theorem keep_two (hg : Core g)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f) (d : E) :
    UniformOn g (endsOf g d)ᶜ := by
  let U := endsOf g d
  let u (x) := decide (x ∈ U)
  have hu : boundary g u ≤ 4 := by
    have h := hg.cut_count U
    have h₂ : U.card = 2 := by simp [U,endsOf,hg.loopless]
    have h₁ : 0 < (univ.filter fun e => (g e).1 ∈ U ∧ (g e).2 ∈ U).card :=
      card_pos.mpr ⟨d,by simp [U,endsOf]⟩
    unfold u
    omega
  intro f hf x hx y hy
  have he : boundary g (fun x => (!u x) && f x) +
      boundary g (fun x => (!u x) && !(f x)) = boundary g u := by
    unfold boundary
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    exact disjoint_colors _ _ _ _ (fun ha hb => hf i (by simpa [u,U] using ha)
      (by simpa [u,U] using hb))
  by_contra hn
  have hx' : u x = false := decide_eq_false (mem_compl.mp hx)
  have hy' : u y = false := decide_eq_false (mem_compl.mp hy)
  have h₁ := hc (fun x => (!u x) && f x) ⟨x,y,by simp [hx',hy',hn]⟩
  have h₂ := hc (fun x => (!u x) && !(f x)) ⟨x,y,by simp [hx',hy',hn]⟩
  omega

theorem balance_at (g : E → V × V) (t : E → 𝔽) {d : E} (hd : d ∈ M)
    (hu : UniformOn g (endsOf g d)ᶜ) :
    ∃ P, Safe g M ∅ P ∧ imbalance t M P = 0 ∧ P ⊆ {d} := by
  by_cases h : imbalance t M ∅ = 0
  · exact ⟨∅,Or.inl (empty_subset _),h,empty_subset _⟩
  exact ⟨{d},Or.inr ⟨rfl,d,hd,rfl,hu⟩,balance_flip t hd h,Subset.rfl⟩

#print axioms keep_two
#print axioms balance_at

end
end RailBridge.Rungs
