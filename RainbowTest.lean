import ConnectedBits

/-!
# A component label test on a subset of vertices

At a vertex with a missing class the label of that class is free.
A change to the free label makes the sum of labels constant.
-/

namespace RailBridge.Paired
open Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [Fintype E]
    {g : E → V × V} {X : Fin 3 → E → Bool} {z : V → ZMod 2}

/-- The label test uses only vertices with value one. -/
def RainbowTest (g : E → V × V) (X : Fin 3 → E → Bool) (z : V → ZMod 2) : Prop :=
  ∀ L : Fin 3 × Bool → V → ZMod 2,
    (∀ j, ∀ e ∈ color (X j.1) j.2, L j (g e).1 = L j (g e).2) →
    (∀ u v, z u = 1 → z v = 1 → (∑ i, L i u) = ∑ i, L i v) →
    ∀ j u v, z u = 1 → z v = 1 → L j u = L j v

theorem active_of_labels
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hz : ∀ v, z v = 1 ↔ ∀ i c, ∃ e ∈ star g v, X i e = c)
    (hs : ∃ s, z s = 1)
    (h : Separates g (fun j : Fin 3 × Bool => color (X j.1) j.2)
      (fun (_ : Unit) _ => (1 : ZMod 2))) :
    ∀ L : Fin 3 × Bool → V → ZMod 2,
      (∀ j, ∀ e ∈ color (X j.1) j.2, L j (g e).1 = L j (g e).2) →
      (∀ u v, z u = 1 → z v = 1 → (∑ i, L i u) = ∑ i, L i v) →
      ∀ j u v, (∃ e ∈ star g u, X j.1 e = j.2) →
        (∃ e ∈ star g v, X j.1 e = j.2) → L j u = L j v := by
  classical
  obtain ⟨s,hs⟩ := hs
  intro L hL ht
  have miss (v : V) : ∃ j : Fin 3 × Bool, z v ≠ 1 →
      ∀ e ∈ star g v, X j.1 e ≠ j.2 := by
    by_cases hv : z v = 1
    · exact ⟨(0,false), fun hn => (hn hv).elim⟩
    have hn := mt (hz v).mpr hv
    push_neg at hn
    obtain ⟨i,c,hc⟩ := hn
    exact ⟨(i,c),fun _ => hc⟩
  choose j hj using miss
  let d (v : V) := (∑ i, L i s) - ∑ i, L i v
  let P (k : Fin 3 × Bool) (v : V) := L k v + if k = j v then d v else 0
  have hp (v) (hv : z v = 1) (k) : P k v = L k v := by
    simp [P,d,ht v s hv hs]
  have ha (k : Fin 3 × Bool) (v : V) (e) (he : e ∈ star g v)
      (hc : X k.1 e = k.2) : P k v = L k v := by
    by_cases hv : z v = 1
    · exact hp v hv k
    have hk : k ≠ j v := by
      intro hkj
      subst k
      exact hj v hv e he hc
    simp [P,hk]
  have hflat (k : Fin 3 × Bool) (e) (he : e ∈ color (X k.1) k.2) :
      P k (g e).1 = P k (g e).2 := by
    have hc := (mem_filter.mp he).2
    rw [ha k _ e (by simp [star, (hl e).symm]) hc, ha k _ e (by simp [star, hl e]) hc]
    exact hL k e he
  have htotal (v) : (∑ k, P k v) = ∑ i, L i s := by
    rw [show (∑ k, P k v) = (∑ i, L i v) + d v by simp [P,sum_add_distrib]]
    exact add_sub_cancel _ _
  have hP := h P hflat (by
    intro _ u v
    simp only [one_mul, htotal])
  rintro k u v ⟨e,he,hc⟩ ⟨f,hf,hd⟩
  rw [← ha k u e he hc, ← ha k v f hf hd]
  exact hP k u v

theorem rainbow_test_of_labels
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hz : ∀ v, z v = 1 ↔ ∀ i c, ∃ e ∈ star g v, X i e = c)
    (hs : ∃ s, z s = 1)
    (h : Separates g (fun j : Fin 3 × Bool => color (X j.1) j.2)
      (fun (_ : Unit) _ => (1 : ZMod 2))) :
    RainbowTest g X z := by
  intro L hL ht j u v hu hv
  exact active_of_labels hl hz hs h L hL ht j u v ((hz u).mp hu j.1 j.2) ((hz v).mp hv j.1 j.2)

#print axioms rainbow_test_of_labels

end
end RailBridge.Paired
