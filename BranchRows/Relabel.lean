import ForkPrices

/-!
# Root prices do not depend on vertex labels or edge order
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V W E D : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]
  {g : E → V × V} {a : D → W × W} {v : V}

/-- Match vertex and edge labels. The orientation of each edge can change. -/
theorem RootedPrices.relabel (q : V ≃ W) (j : E ≃ D)
    (h : ∀ e, a (j e) = (q (g e).1, q (g e).2) ∨ a (j e) = (q (g e).2, q (g e).1))
    (hr : RootedPrices g v) : RootedPrices a (q v) := by
  have hs (i : V) : (star g i).image j = star a (q i) := by
    ext d
    obtain ⟨e,rfl⟩ := j.surjective d
    rcases h e with he|he <;> simp [star,he,iff_comm]
  have ht (i : V) : (star a (q i)).image j.symm = star g i := by
    rw [← hs,image_image]
    simp [Function.comp_def]
  intro w hw C hC h0
  let p (i : V) (x : E → Bool) := C (q i) (x ∘ j.symm)
  have hp (i) : StarPrice (star g i) (p i) := by
    rw [← ht]
    exact (hC _).transport j.symm.injective.injOn
  obtain ⟨P,hP,hreply⟩ := hr (w ∘ j) (fun e => hw _) p hp (by funext x; simp [p,h0])
  refine ⟨fun y => P (y ∘ j),?_,?_⟩
  · rw [← hs]
    exact hP.transport j.injective.injOn
  intro y hy
  rw [← hs,sum_image j.injective.injOn] at hy
  obtain ⟨x,H,hx,hy',ha,hc⟩ := hreply (y ∘ j) hy
  refine ⟨x ∘ j.symm,H.image j,?_,?_,?_,?_⟩
  · intro u
    obtain ⟨i,rfl⟩ := q.surjective u
    rw [← hs,sum_image j.injective.injOn]
    simpa using hx i
  · intro d hd
    rw [← hs] at hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    simpa using hy' e he
  · intro c f hf b b' hb hb'
    obtain ⟨i,rfl⟩ := q.surjective b
    obtain ⟨i',rfl⟩ := q.surjective b'
    refine ha c (f ∘ q) ?_ i i' (fun e => hb (congrArg q e)) (fun e => hb' (congrArg q e))
    intro e he hl hr'
    have hj : j e ∈ color (x ∘ j.symm) c ∪ H.image j := by simpa [color] using he
    have hh := hf _ hj
    rcases h e with he|he
    · simp only [he,ne_eq,q.injective.eq_iff] at hh
      exact hh hl hr'
    · simp only [he,ne_eq,q.injective.eq_iff] at hh
      exact (hh hr' hl).symm
  · rw [sum_image j.injective.injOn, ← Equiv.sum_comp q (fun i => C i (x ∘ j.symm)),
      ← Equiv.sum_comp j w]
    exact hc

#print axioms RootedPrices.relabel

end
end RailBridge.Paired
