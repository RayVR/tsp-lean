import SixBlocks.Regular

/-!
# Six ports in arbitrary order

Each selected edge has two ends. The six new links retain the color
of the selected edge at each end. A mixed triple prescribes one color
on two ports and the other on four.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {V E W F : Type} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    {g : E ⊕ Fin 3 → V × V} {d : F → W × W} {t : Hub → W}
    {k m n : ℕ} {T : Fin m → Fin 3 → F} {p : Fin n → E ⊕ Fin 3 → Bool}
    {Z : Fin n × Bool → Finset (E ⊕ Fin 3)}

abbrev Order := Fin 3 × Bool ≃ Hub

def pins (t : Hub → W) (a : Order) (i : Fin 3) := (t (a (i,false)), t (a (i,true)))

def requestAt (a : Order) (u : Fin 3 → Bool) (w : Hub) := u (a.symm w).1

theorem prescribe (a : Order) {u : Fin 3 → Bool} (h : PathSubtour.Nonconstant u) :
    ∃ b, (color (requestAt a u) b).card = 2 := by
  have hc : ∃ b, (color u b).card = 1 := by
    have h₀ : ∀ r s t : Bool, PathSubtour.Nonconstant (![r,s,t] : Fin 3 → Bool) →
        ∃ b, (color ![r,s,t] b).card = 1 := by
      unfold PathSubtour.Nonconstant
      decide
    have he : u = ![u 0,u 1,u 2] := by funext i; fin_cases i <;> rfl
    rw [he] at h ⊢
    exact h₀ _ _ _ h
  obtain ⟨b,hb⟩ := hc
  refine ⟨b,?_⟩
  rw [color,card_filter,← Equiv.sum_comp a,Fintype.sum_prod_type]
  rw [color,card_filter] at hb
  simp only [requestAt,Equiv.symm_apply_apply,Fintype.sum_bool,sum_add_distrib,hb]

omit [Fintype W] in
theorem order_sum {A : Type} [AddCommMonoid A] (t : Hub → W)
    (a : Order) (u : Fin 3 → Bool) (b : Bool) (f : W → A) :
    (∑ w ∈ color (requestAt a u) b, f (t w)) =
      ∑ i ∈ color u b, (f (pins t a i).1 + f (pins t a i).2) := by
  rw [color,color,sum_filter,sum_filter,← Equiv.sum_comp a,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : u i = b <;> simp [requestAt,Fintype.sum_bool,h,pins,add_comm]

omit [Fintype V] [Fintype W] in
theorem join_even {q : Fin n → F → Bool} {j : Fin n}
    {a : Order} {b : Bool} (he : EvenState g (color (p j) b))
    (hq : ∀ f : W → ZMod 2, (∑ u ∈ color (q j) b, (f (d u).1 + f (d u).2)) +
      (∑ w ∈ color (requestAt a (ports p j)) b, f (t w)) = 0) :
    EvenState (extend g d (pins t a))
      (color (extendRows p q j) b) := by
  intro f
  rw [expand_sum,he (fun v => f (.inl v)),zero_add]
  have h := hq (fun v => f (.inr v))
  rw [order_sum] at h
  exact h

theorem join_regular [DecidableEq W] (a : Order)
    (hr : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 4 * ∑ v, q v)
    (hd : ∀ v, incidences d t (fun _ => true) (fun _ => true) true v = 4)
    (f : V ⊕ W → ℕ) :
    (∑ e, (f (extend g d (pins t a) e).1 + f (extend g d (pins t a) e).2)) =
      4 * ∑ v, f v := by
  let z (_ : Unit) (_ : E ⊕ Fin 3) := true
  let y (_ : Unit) (_ : F) := true
  have h := expand_sum g d (pins t a) z y () true f
  have he : color (extendRows z y ()) true = univ := by
    ext e
    rcases e with e|⟨i,b⟩|u <;> simp [color,extendRows,z,y]
  rw [he,← order_sum t a (ports z ()) true (fun v => f (.inr v))] at h
  rw [h,Fintype.sum_sum_type,mul_add]
  congr 1
  · simpa [color,z] using hr (fun v => f (.inl v))
  have hh := evaluation d t (fun _ => true) (fun _ => true) true (fun v => f (.inr v))
  simpa only [hd,← mul_sum] using hh.symm

#print axioms prescribe
#print axioms join_even
#print axioms join_regular

end
end RailBridge.SixBlock
