import CubicShores.Matching

/-!
# Proper colors with two prescribed edges of one color
-/

namespace CubicShores
open Finset

variable {E : Type} [DecidableEq E] {A : Finset E} {p q : E → Finset E}
    {X Y U W : Finset E}

variable {a b d : E} {M : Finset E}

def remove (p : E → Finset E) (M : Finset E) (e : E) := p e \ M

theorem Stars.two (h : Stars A p 3) (hm : Hits A p M) (he : a ∈ A) :
    (p a \ M).card = 2 := by
  obtain ⟨f,hf,hu⟩ := hm he
  have ht : p a ∩ M = {f} := by
    ext e
    exact ⟨fun x => mem_singleton.mpr (hu _ (mem_inter.mp x)),fun x =>
      (mem_singleton.mp x).symm ▸ mem_inter.mpr hf⟩
  have hs := card_sdiff_add_card_inter (p a) M
  rw [ht,h.size he,card_singleton] at hs
  omega

theorem Stars.remove (h : Stars A p 3) (hm : Hits A p M) :
    Stars (A \ M) (CubicShores.remove p M) 2 where
  self _ he := mem_sdiff.mpr ⟨h.self (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩
  sub _ he := sdiff_subset_sdiff (h.sub (mem_sdiff.mp he).1) (Subset.refl _)
  eq _ he _ hf := congrArg (fun s => s \ M) (h.eq (mem_sdiff.mp he).1 (mem_sdiff.mp hf).1)
  size _ he := h.two hm (mem_sdiff.mp he).1

def complete (M : Finset E) (c : E → Fin 2) (e : E) : Fin 3 :=
  if e ∈ M then 0 else (c e).succ

theorem Stars.complete (h : Stars A p 3) (hm : Hits A p M) {c : E → Fin 2}
    (hc : Colors (A \ M) (CubicShores.remove p M) c) :
    Colors A p (CubicShores.complete M c) := by
  intro e he k
  cases k using Fin.cases with
  | zero =>
    have h0 (f : E) : CubicShores.complete M c f = 0 ↔ f ∈ M := by
      by_cases hf : f ∈ M <;> simp [CubicShores.complete,hf]
    simpa only [h0] using hm he
  | succ i =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (p e \ M).card by rw [h.two hm he]; decide)
    have hxa := mem_sdiff.mp hx
    have hi := hc (e := x) (mem_sdiff.mpr ⟨h.sub he hxa.1,hxa.2⟩) i
    unfold CubicShores.remove at hi
    rw [h.eq he hxa.1] at hi
    have hs (f : E) : CubicShores.complete M c f = i.succ ↔ f ∉ M ∧ c f = i := by
      by_cases hf : f ∈ M <;> simp [CubicShores.complete,hf,Ne.symm (Fin.succ_ne_zero i)]
    simpa only [hs,mem_sdiff,and_assoc] using hi

theorem Cubic.pair (h : Cubic A p q) (ha : a ∈ A) (hb : b ∈ A)
    (hpa : p a ≠ p b) (hqa : q a ≠ q b) (hd : d ∈ p a) (hd' : d ∈ q b) :
    ∃ c, Tait A p q c ∧ c a = c b := by
  obtain ⟨M,h₁,h₂,hp,hq⟩ := h.prescribed ha hb hpa hqa hd hd'
  obtain ⟨c,cp,cq⟩ := color (by decide : 0 < 2) (h.left.remove hp) (h.right.remove hq)
  exact ⟨complete M c,⟨h.left.complete hp cp,h.right.complete hq cq⟩,by simp [complete,h₁,h₂]⟩

#print axioms Cubic.pair

end CubicShores
