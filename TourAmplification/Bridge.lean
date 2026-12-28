import TourAmplification.Segment

/-!
# Join two graphs in series by one bridge
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section

variable {U V E F : Type} [Fintype E] [Fintype F]
    {g : E → U × U} {h : F → V × V} {s t : U} {u v : V}
    {x w : E → ℝ} {y z : F → ℝ} {d : ℕ} {L A B D M P Q : ℝ}

/-- The bridge goes from the end of the first graph to the start of the second. -/
def join (g : E → U × U) (h : F → V × V) (t : U) (u : V) :
    E ⊕ F ⊕ Unit → (U ⊕ V) × (U ⊕ V)
  | .inl e => (.inl (g e).1, .inl (g e).2)
  | .inr (.inl f) => (.inr (h f).1, .inr (h f).2)
  | .inr (.inr _) => (.inl t, .inr u)

def extend {R : Type} (x : E → R) (y : F → R) (a : R) : E ⊕ F ⊕ Unit → R :=
  Sum.elim x (Sum.elim y (fun _ => a))

theorem mass_join (a : U ⊕ V → Bool) :
    mass (join g h t u) (extend x y 1) a =
      mass g x (a ∘ Sum.inl) + mass h y (a ∘ Sum.inr) +
        if a (.inl t) ≠ a (.inr u) then 1 else 0 := by
  simp [mass,join,extend,Fintype.sum_sum_type,add_assoc]

theorem crossing_join (m : E ⊕ F ⊕ Unit → ℕ) (a : U → Bool) (b : V → Bool) :
    crossing (join g h t u) m (Sum.elim a b) =
      crossing g (m ∘ Sum.inl) a + crossing h (fun e => m (.inr (.inl e))) b +
        if a t ≠ b u then m (.inr (.inr ())) else 0 := by
  simp [crossing,join,Fintype.sum_sum_type,add_assoc]

theorem join_price (m : E ⊕ F ⊕ Unit → ℕ) (C : ℝ) :
    price (extend w z C) m =
      price w (m ∘ Sum.inl) + price z (fun e => m (.inr (.inl e))) +
        C * m (.inr (.inr ())) := by
  simp [price,extend,Fintype.sum_sum_type,add_assoc]

theorem add_scale {l r : ℝ}
    (hl : ∃ k : ℕ, Even k ∧ (d : ℝ) * l = k)
    (hr : ∃ k : ℕ, Even k ∧ (d : ℝ) * r = k) :
    ∃ k : ℕ, Even k ∧ (d : ℝ) * (l + r) = k := by
  obtain ⟨i,hi,hli⟩ := hl
  obtain ⟨j,hj,hrj⟩ := hr
  exact ⟨i+j, hi.add hj, by rw [mul_add,hli,hrj,Nat.cast_add]⟩

theorem Data.join (hg : Data d g x w L) (hh : Data d h y z M)
    (t : U) (u : V) (hd : Even d) {C : ℝ} (hc : 0 ≤ C) :
    Data d (TourAmplification.join g h t u) (extend x y 1) (extend w z C) (L + M + C) := by
  constructor
  · rintro (e|f|_)
    · simpa [TourAmplification.join] using hg.distinct e
    · simpa [TourAmplification.join] using hh.distinct f
    · simp [TourAmplification.join]
  · rintro (e|f|_)
    · exact hg.pos e
    · exact hh.pos f
    · exact zero_le_one
  · rintro (e|f|_)
    · exact hg.cost e
    · exact hh.cost f
    · exact hc
  · rintro (e|f|_)
    · exact hg.scale e
    · exact hh.scale f
    · exact ⟨d, mul_one _⟩
  · intro f
    rw [mass_join]
    refine add_scale (add_scale (hg.parity _) (hh.parity _)) ?_
    split
    · exact ⟨d,hd,mul_one _⟩
    · exact ⟨0,Even.zero,by simp⟩
  · simp [extend,Fintype.sum_sum_type, hg.value,hh.value,add_assoc]

theorem Segment.cuts_join (hg : Segment d g x w s t L A B D)
    (hh : Segment d h y z u v M P Q D)
    (a : U ⊕ V → Bool) (ha : Nonconstant a) :
    (if a (.inl s) = a (.inr v) then 2 else 1) ≤
      mass (join g h t u) (extend x y 1) a := by
  rw [mass_join]
  have hl := hg.nonneg (a ∘ Sum.inl)
  have hr := hh.nonneg (a ∘ Sum.inr)
  by_cases hc : a (.inl s) = a (.inr v)
  · rw [if_pos hc]
    by_cases hf : a (.inl s) = a (.inl t)
    · by_cases hj : a (.inr u) = a (.inr v)
      · by_cases hx : Nonconstant (a ∘ Sum.inl)
        · have hL := hg.cuts _ hx
          rw [if_pos (show (a ∘ Sum.inl) s = (a ∘ Sum.inl) t from hf)] at hL
          split <;> linarith
        have hy : Nonconstant (a ∘ Sum.inr) := by
          by_contra hq
          have hml (i : U) : a (.inl i) = a (.inl s) := not_not.mp (fun hn => hx ⟨i,s,hn⟩)
          have hmr (i : V) : a (.inr i) = a (.inr v) := not_not.mp (fun hn => hq ⟨i,v,hn⟩)
          obtain ⟨i,j,hn⟩ := ha
          apply hn
          cases i <;> cases j <;> simp only [hml,hmr,hc]
        have hR := hh.cuts _ hy
        rw [if_pos (show (a ∘ Sum.inr) u = (a ∘ Sum.inr) v from hj)] at hR
        split <;> linarith
      have hR := hh.cuts (a ∘ Sum.inr) ⟨u,v,hj⟩
      rw [if_pos (show a (.inl t) ≠ a (.inr u) from fun he =>
        hj (he.symm.trans (hf.symm.trans hc)))]
      split at hR <;> linarith
    have hL := hg.cuts (a ∘ Sum.inl) ⟨s,t,hf⟩
    by_cases he : a (.inl t) ≠ a (.inr u)
    · rw [if_pos he]
      split at hL <;> linarith
    have hj : a (.inr u) ≠ a (.inr v) := fun hi =>
      hf (hc.trans ((not_not.mp he).trans hi).symm)
    have hR := hh.cuts (a ∘ Sum.inr) ⟨u,v,hj⟩
    rw [if_neg he]
    split at hL <;> split at hR <;> linarith
  rw [if_neg hc]
  by_cases he : a (.inl t) ≠ a (.inr u)
  · rw [if_pos he]
    linarith
  rw [if_neg he]
  by_cases hf : a (.inl s) = a (.inl t)
  · have hj : a (.inr u) ≠ a (.inr v) := fun hi =>
      hc (hf.trans ((not_not.mp he).trans hi))
    have hR := hh.cuts (a ∘ Sum.inr) ⟨u,v,hj⟩
    split at hR <;> linarith
  have hL := hg.cuts (a ∘ Sum.inl) ⟨s,t,hf⟩
  split at hL <;> linarith

end
end TourAmplification
