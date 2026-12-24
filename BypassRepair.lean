import BypassColors
import ForkInterior

/-!
# The cost to restore the three edges

The repair uses the middle edge. The shortcut needs no other repair
in its own color. If the smaller repair uses the shortcut, one of the
two outer edges suffices for the other color.
-/

namespace RailBridge.Paired.Bypass
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {t v : V} {e p q : E} {i j : Rest v}
    {x y : E → Bool} {H : Finset E} {w : E → ℝ}
    (h : Bypass g t v e p q i j) {u : Rest v} (hu : u.val ≠ t)

def price (e p q : E) (w : E → ℝ) (d : E) : ℝ :=
  if d = p then max (w p) (w q) else if d = e ∨ d = q then 0 else w d

include h

omit [DecidableEq V] [Fintype E] h in
theorem price_sum (w : E → ℝ) (H : Finset E) :
    (∑ d ∈ H, price e p q w d) =
      (∑ d ∈ H \ {e,p,q}, w d) + if p ∈ H then max (w p) (w q) else 0 := by
  have hw (d : E) : price e p q w d =
      (if d ∉ ({e,p,q} : Finset E) then w d else 0) +
        if d = p then max (w p) (w q) else 0 := by
    by_cases hp : d = p
    · simp [hp,price]
    by_cases hd : d = e ∨ d = q <;> simp [price,hp,hd]
  rw [show H \ {e,p,q} = H.filter fun d => d ∉ ({e,p,q} : Finset E) by ext; simp,
    sum_filter]
  simp only [hw,sum_add_distrib,sum_ite_eq']

theorem total (w : E → ℝ) :
    (∑ d, price e p q w d) + w e + min (w p) (w q) = ∑ d, w d := by
  have hs := sum_sdiff (f := w) (subset_univ ({e,p,q} : Finset E))
  rw [sum_insert (by simp [h.ep,h.eq']),sum_pair h.pq] at hs
  rw [price_sum,if_pos (mem_univ _)]
  linarith only [hs,max_add_min (w p) (w q)]

include hu

private theorem through (hy : ∀ b, Away h.graph u (color y b ∪ H))
    (hx : ∀ d, d ≠ e → x d = y (port p q d)) (b : Bool) (f : V → Bool)
    (hf : ∀ d ∈ color x b ∪ insert e (H \ {e,p,q}), (g d).1 ≠ u.val →
      (g d).2 ≠ u.val → f (g d).1 = f (g d).2)
    (hp : b ≠ y p → i ≠ u → j ≠ u → p ∈ H → f i.val = f j.val) :
    ∀ a z, a ≠ u.val → z ≠ u.val → f a = f z := by
  have htv : f t = f v := by
    have he := hf e (mem_union_right _ (mem_insert_self _ _))
    rcases h.ends with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] at he
    · exact he hu.symm (Ne.symm u.property)
    exact (he (Ne.symm u.property) hu.symm).symm
  have he (a : V) : f (fold h.tv a).val = f a := by
    by_cases ha : a = v <;> simp [fold,ha,htv]
  have hne (a : V) (ha : a ≠ u.val) : fold h.tv a ≠ u := by
    by_cases hv : a = v <;> simp [fold,hv,Subtype.ext_iff,hu.symm,ha]
  intro a z ha hz
  rw [← he a,← he z]
  refine hy b (fun d => f d.val) ?_ _ _ (hne _ ha) (hne _ hz)
  intro d hd h₁ h₂
  by_cases hd₁ : d = p
  · subst d
    simp only [graph,if_true] at h₁ h₂ ⊢
    by_cases hcol : p ∈ color y b
    · have hcol' := (mem_filter.mp hcol).2
      have hpi := hf p (mem_union_left _ (by simp [color,hx _ h.ep.symm,port,hcol']))
      have hqj := hf q (mem_union_left _ (by simp [color,hx _ h.eq'.symm,port,hcol']))
      have hia : i.val ≠ u.val := fun h => h₁ (Subtype.ext h)
      have hja : j.val ≠ u.val := fun h => h₂ (Subtype.ext h)
      have hti : f t = f i.val := by
        rcases h.left with hl|hl <;> rw [hl] at hpi
        · exact hpi hu.symm hia
        exact (hpi hia hu.symm).symm
      have hvj : f v = f j.val := by
        rcases h.right with hr|hr <;> rw [hr] at hqj
        · exact hqj (Ne.symm u.property) hja
        exact (hqj hja (Ne.symm u.property)).symm
      exact hti.symm.trans (htv.trans hvj)
    have hn : b ≠ y p := fun heq => hcol (by simp [color,heq])
    exact hp hn h₁ h₂ ((mem_union.mp hd).resolve_left hcol)
  by_cases hd₂ : d = q
  · simp [graph,hd₁,hd₂,h.pq.symm]
  simp only [graph,if_neg hd₁,if_neg hd₂,merge,he] at h₁ h₂ ⊢
  by_cases hd₃ : d = e
  · subst d
    rcases h.ends with ⟨hl,hr⟩|⟨hl,hr⟩ <;> simp [hl,hr,htv]
  apply hf d _ (fun he => h₁ (by simp [he,fold,u.property]))
    (fun he => h₂ (by simp [he,fold,u.property]))
  rcases mem_union.mp hd with hd|hd
  · exact mem_union_left _ (by simpa [color,hx d hd₃,port,hd₂] using hd)
  exact mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr
    ⟨hd,by simp [hd₃,hd₁,hd₂]⟩))

theorem repair (hw : ∀ d, 0 ≤ w d) (hy : ∀ b, Away h.graph u (color y b ∪ H))
    (hx : ∀ d, d ≠ e → x d = y (port p q d)) :
    ∃ L : Finset E, (∀ b, Away g u.val (color x b ∪ L)) ∧
      (∑ d ∈ L, w d) ≤ w e + ∑ d ∈ H, price e p q w d := by
  let K := insert e (H \ {e,p,q})
  let X (b : Bool) (f : V → Bool) := ∀ d ∈ color x b ∪ K, (g d).1 ≠ u.val →
    (g d).2 ≠ u.val → f (g d).1 = f (g d).2
  have he (b f) (hf : X b f) : f t = f v := by
    have ht := hf e (mem_union_right _ (mem_insert_self _ _))
    rcases h.ends with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] at ht
    · exact ht hu.symm (Ne.symm u.property)
    exact (ht (Ne.symm u.property) hu.symm).symm
  have hs : (∑ d ∈ K, w d) = w e + ∑ d ∈ H \ {e,p,q}, w d :=
    sum_insert (by simp)
  rw [price_sum,← add_assoc,← hs]
  by_cases need : p ∈ H ∧ i ≠ u ∧ j ≠ u
  case neg =>
    refine ⟨K,fun b f hf => h.through hu hy hx b f hf
      (fun _ hi hj hp => (need ⟨hp,hi,hj⟩).elim),?_⟩
    exact le_add_of_nonneg_right (by split <;> [exact le_max_of_le_left (hw _); exact le_rfl])
  obtain ⟨hp,hi,hj⟩ := need
  have hxi (f₁ f₂ : V → Bool) (h₁ : X (!y p) f₁) (h₂ : X (!y p) f₂) :
      X (!y p) (fun a => f₁ a ^^ f₂ a) := by
    intro d hd ht hv
    dsimp only
    rw [h₁ d hd ht hv,h₂ d hd ht hv]
  have hchoice := cut_choice (X (!y p)) hxi i j t u
    (fun h => hi (Subtype.ext h)) hu.symm
    (fun f hf hij => h.through hu hy hx _ _ hf (fun _ _ _ _ => hij))
  have hk (d) (b : Bool) (f : V → Bool)
      (hf : ∀ a ∈ color x b ∪ insert d K, (g a).1 ≠ u.val →
        (g a).2 ≠ u.val → f (g a).1 = f (g a).2) : X b f :=
    fun _ ha => hf _ (union_subset_union Subset.rfl (subset_insert _ _) ha)
  have own (f) (hf : X (y p) f) := h.through hu hy hx (y p) f hf (fun hn => (hn rfl).elim)
  rw [if_pos hp]
  rcases hchoice with h₁|h₂
  · refine ⟨insert p K,?_,by
      rw [sum_insert (show p ∉ K by simp [K,h.ep.symm]),add_comm]
      exact add_le_add_left (le_max_left _ _) _⟩
    intro b f hf
    rcases (show ∀ a b : Bool, a = b ∨ a = !b by decide) b (y p) with rfl|rfl
    · exact own f (hk _ _ _ hf)
    apply h₁ f (hk _ _ _ hf)
    have hs' := hf p (mem_union_right _ (mem_insert_self _ _))
    have hia : i.val ≠ u.val := fun h => hi (Subtype.ext h)
    rcases h.left with hl|hl <;> rw [hl] at hs'
    · exact (hs' hu.symm hia).symm
    exact hs' hia hu.symm
  refine ⟨insert q K,?_,by
    rw [sum_insert (show q ∉ K by simp [K,h.eq'.symm]),add_comm]
    exact add_le_add_left (le_max_right _ _) _⟩
  intro b f hf
  rcases (show ∀ a b : Bool, a = b ∨ a = !b by decide) b (y p) with rfl|rfl
  · exact own f (hk _ _ _ hf)
  apply h₂ f (hk _ _ _ hf)
  rw [he _ _ (hk _ _ _ hf)]
  have hs' := hf q (mem_union_right _ (mem_insert_self _ _))
  have hja : j.val ≠ u.val := fun h => hj (Subtype.ext h)
  rcases h.right with hr|hr <;> rw [hr] at hs'
  · exact (hs' (Ne.symm u.property) hja).symm
  exact hs' hja (Ne.symm u.property)

#print axioms repair

end
end RailBridge.Paired.Bypass
