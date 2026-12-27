import Rungs.Fees
import Rungs.Tariff

/-!
# Repeated joins without a prescribed correspondence of the two rails
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V W E F H K : Type} [Fintype E] [Fintype F] [Fintype H] [Fintype K]
variable {g : E → V × V} {l : F → W × W}
    {a : Option H → Pin → V} {b : Option K → Pin → W} {π : Pin ≃ Pin}
    {t : H ⊕ K → 𝔽} {u v : 𝔽} {x : E → Bool} {y : F → Bool}
    {s : Option H → Use} {z : Option K → Use}
variable {n : E → ℕ} {m : F → ℕ}

theorem Flexible.reindex {A : H → Pin → V} (hg : Flexible g n A) (ρ : K ≃ H) :
    Flexible g n (A ∘ ρ) := by
  intro t d c r
  obtain ⟨x,s,hx,hw⟩ := hg (t ∘ ρ.symm) (d.map ρ) c (r ∘ ρ.symm)
  refine ⟨x,s ∘ ρ,⟨?_,?_⟩,?_⟩
  · intro q
    have h := hx.even q
    rw [← Equiv.sum_comp ρ] at h
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using h
  · intro f hf hm
    apply hx.connected f hf
    intro i hi
    obtain ⟨j,rfl⟩ := ρ.surjective i
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    exact hm j (fun h => hi (by rw [← h]; rfl))
  unfold fee allowanceSum at hw
  rw [← Equiv.sum_comp ρ,← Equiv.sum_comp ρ] at hw
  simpa only [Function.comp_apply,Equiv.symm_apply_apply,fee,allowanceSum] using hw

/-- Choose one opening on each side. Remove both pairs of rails.
Any bijection of their pins gives a new system with the same property. -/
theorem Flexible.splice (hg : Flexible g n a) (hl : Flexible l m b) (π : Pin ≃ Pin) :
    Flexible (Rungs.splice g a l b π) (quota n m) (remaining a b) := by
  classical
  intro t d c r
  obtain ⟨u,v,k,hk⟩ := align π
  let P := fun p : (E → Bool) × (Option H → Use) =>
    Realizes g a (includeAt u (t ∘ Sum.inl)) (some (leftSlot d)) p.1 p.2
  let Q := fun p : (F → Bool) × (Option K → Use) =>
    Realizes l b (includeAt v (t ∘ Sum.inr)) (some (rightSlot d)) p.1 p.2
  let L := excess n (c ∘ Sum.inl) (r ∘ Sum.inl) (linkCost u (fun p => c (.inr (.inr p))))
  let R := excess m (fun e => c (.inr (.inl e))) (r ∘ Sum.inr) (fun _ => 0)
  have hc (w : Use → ℝ) : ∃ x y, P x ∧ Q y ∧
      L x + R y + w (shift k (y.2 none)) ≤ w (x.2 none) := by
    obtain ⟨x,hx,h⟩ := charge hg (includeAt u (t ∘ Sum.inl)) (some (leftSlot d))
      (c ∘ Sum.inl) (r ∘ Sum.inl) (linkCost u (fun p => c (.inr (.inr p))))
      (fun i => -(w i / 6))
    obtain ⟨y,hy,h'⟩ := charge hl (includeAt v (t ∘ Sum.inr)) (some (rightSlot d))
      (fun e => c (.inr (.inl e))) (r ∘ Sum.inr) (fun _ => 0)
      (fun i => w (shift k i) / 6)
    rw [sum_neg_distrib] at h
    rw [sum_shift k (fun i => w i / 6)] at h'
    refine ⟨x,y,hx,hy,?_⟩
    unfold L R
    linarith
  obtain ⟨⟨x,s⟩,⟨y,z⟩,hx,hy,he,hw⟩ := match_price P Q (fun p => p.2 none)
    (fun p => shift k (p.2 none)) L R hc
  have hs : samePins π u v s z := by
    change s none = shift k (z none) at he
    intro p
    rw [← hk,he,shift_twice]
  exact ⟨_,_,splice_realizes hs hx hy,spliced_price c r hw⟩

#print axioms Flexible.reindex
#print axioms Flexible.splice

end
end RailBridge.Rungs
