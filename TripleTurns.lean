import SixTreeRoots

/-!
# Three connected rows at a four-edge cut

At turn one the three masks form a triangle on three ports.
Each division occurs once. Any local decomposition can supply
the first row after a permutation. At turn zero only the given
division can occur.
-/

namespace CutParityLaw.Six

open Finset RailBridge PathPair
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype E] {g : E → V × V} {a : Fin 4 → V}

/-- Each internal edge occurs twice. The prescribed bits are the boundary parities. -/
def FillsThree (g : E → V × V) (a : Fin 4 → V) (w : Fin 3 → Fin 4 → Bool) : Prop :=
  ∃ (r : Fin 3 → Pattern) (W : Fin 3 → E → ℕ),
    (∀ i j, parity (r i) j = w i j) ∧ (∀ e, (∑ i, W i e) = 2) ∧
    ∀ i, Fills g a (r i) (W i)

/-- The first row takes one side of the division.
The second row takes the even set. The third takes their symmetric difference. -/
def layout (p : Pattern) (f : Fin 4 → Bool) (s : Bool) (i : Fin 3) (j : Fin 4) : Bool :=
  mask (parity p j) (f j) (triple s i)

/-- Turn one accepts each triangle. Turn zero accepts the division d. -/
def TripleRows (g : E → V × V) (a : Fin 4 → V) (t : 𝔽) (d : Fin 4) : Prop :=
  ∀ p : Pattern, p.1 < 3 → ∀ f : Fin 4 → Bool, (∑ j, bit (f j)) = 0 →
    turn p f = t → (t ≠ 1 → p.1 = d) → ∀ s, FillsThree g a (layout p f s)

theorem Accepts.three {p : Pattern} {f : Fin 4 → Bool} (h : Accepts g a p f) (s : Bool) :
    FillsThree g a (layout p f s) := by
  obtain ⟨r,H,J,hr,hl,_,hw⟩ := h
  exact ⟨r ∘ triple s,fun i => H (triple s i) + J (triple s i),fun i => hr _,
    fun e => (hl e).triple_sum s,fun i => hw _⟩

theorem Flexible.three (h : Flexible g a) {t : 𝔽} {d : Fin 4} (hd : t ≠ 1 → d ≠ 2) :
    TripleRows g a t d := by
  intro p hp f hf ht h' s
  apply Accepts.three
  exact h p hp f hf (by rw [ht]; exact fun h => (h' h) ▸ hd h)

theorem TripleRows.change {d : Fin 4} (h : TripleRows g a 1 d) (d' : Fin 4) :
    TripleRows g a 1 d' :=
  fun p hp f hf ht _ => h p hp f hf ht (fun hn => (hn rfl).elim)

private theorem rotate {p b : Pattern} (hp : p.1 < 3) (hb : b.1 < 3)
    {f : Fin 4 → Bool} (hf : (∑ j, bit (f j)) = 0) (ht : turn p f ≠ 1 → p.1 = b.1)
    (s : Bool) :
    ∃ v : Fin 4 → Bool, (∑ j, bit (v j)) = 0 ∧ turn b v = turn p f ∧
      ∃ (z : Bool) (σ : Equiv.Perm (Fin 3)), ∀ i j, layout b v z (σ i) j = layout p f s i j := by
  obtain ⟨q,rfl⟩ := even_pattern f hf
  have first : ∀ p q b : Pattern, p.1 < 3 → b.1 < 3 →
      (turn p (parity q) ≠ 1 → p.1 = b.1) → ∀ s : Bool,
      ∃ k : Fin 3, ∃ z : Bool, ∀ j, layout p (parity q) s k j = (parity b j ^^ z) := by
    simp only [turn,Fin.sum_univ_four]
    decide
  obtain ⟨k,z,hz⟩ := first p q b hp hb ht s
  let σ := Equiv.swap 0 k
  let v := layout p (parity q) s (σ 1)
  have hm : ∀ i j, layout b v z (σ i) j = layout p (parity q) s i j := by
    have h : ∀ a b c s z : Bool, ∀ k : Fin 3, mask a b (triple s k) = (c ^^ z) →
        ∀ i, mask c (mask a b (triple s (Equiv.swap 0 k 1)))
          (triple z (Equiv.swap 0 k i)) = mask a b (triple s i) := by decide
    exact fun i j => h _ _ _ _ _ _ (hz j) i
  have he : ∀ p q : Pattern, ∀ s k, (∑ j, bit (layout p (parity q) s k j)) = 0 := by
    simp only [Fin.sum_univ_four]
    decide
  refine ⟨v,he _ _ _ _,?_,z,σ,hm⟩
  have h : ∀ p q : Pattern, ∀ s k,
      (∑ j, if layout p (parity q) s k j then
        bit (layout p (parity q) s (Equiv.swap 0 k 1) j) else 0) = turn p (parity q) := by
    simp only [turn,Fin.sum_univ_four]
    decide
  have hv : (∑ j, if (parity b j ^^ z) then bit (v j) else 0) = turn p (parity q) := by
    simp_rw [← hz]
    exact h _ _ _ _
  have hsum : (∑ j, bit (v j)) = 0 := he _ _ _ _
  cases z
  · simpa [turn] using hv
  have hcomp : (∑ j, if (parity b j ^^ true) then bit (v j) else 0) + turn b v = 0 := by
    refine Eq.trans ?_ hsum
    rw [turn,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    cases parity b j <;> simp
  rw [hv] at hcomp
  exact (show ∀ a b : 𝔽, a + b = 0 → b = a by decide) _ _ hcomp

/-- The choice of first pair is local to the block. -/
theorem TripleRows.of_pair {t : 𝔽} (b : Pattern) (hb : b.1 < 3)
    (h : ∀ v : Fin 4 → Bool, (∑ j, bit (v j)) = 0 → turn b v = t →
      ∀ z, FillsThree g a (layout b v z)) : TripleRows g a t b.1 := by
  intro p hp f hf ht hd s
  obtain ⟨v,hv,ht',z,σ,hσ⟩ := rotate hp hb hf (by rwa [ht]) s
  obtain ⟨r,W,hr,hw,hfill⟩ := h v hv (ht'.trans ht) z
  exact ⟨r ∘ σ,W ∘ σ,fun i j => (hr _ _).trans (hσ i j),
    fun e => (Equiv.sum_comp σ (fun i => W i e)).trans (hw e),fun i => hfill _⟩

theorem Top.three (h : Top g a) : TripleRows g a 1 0 := by
  obtain ⟨p,hp,hs⟩ := h
  apply TripleRows.change (d := p.1)
  apply TripleRows.of_pair p hp
  intro f hf ht s
  obtain ⟨q,rfl⟩ := even_pattern f hf
  have hq : ∀ p q : Pattern, turn p (parity q) = 1 → q.1 < 3 := by
    simp only [turn,Fin.sum_univ_four]
    decide
  exact (hs q (hq p q ht) hf ht).three s

private theorem positive {p : Pattern} (h : (∑ j, (parity p j).toNat) = 2) :
    0 < corner 0 p.1 p.2 := by
  have hp : p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 := by
    simp only [Fin.sum_univ_four] at h
    decide +revert
  simp [corner,hp]

/-- Use every internal edge twice and three specified root edges twice.
Each walk connects all vertices even after deletion of the root. -/
def Omits (g : E → V × V) (a : Fin 4 → V) (d : Fin 4) : Prop :=
    ∃ W : Fin 3 → E ⊕ Fin 4 → ℕ,
      (∀ i, Connected (close g a) (univ.filter fun e => 0 < W i e)) ∧
      (∀ i z, Even (crossing (close g a) (W i) z)) ∧
      (∀ i, Connected g (univ.filter fun e => 0 < W i (.inl e))) ∧
      (∀ i, (∑ j, W i (.inr j)) = 2) ∧
      (∀ e, (∑ i, W i (.inl e)) = 2) ∧
      ∀ j, (∑ i, W i (.inr j)) = if j = d then 0 else 2

theorem omit_of_pair (p : Pattern) (hp : p.1 < 3) (d : Fin 4)
    (h : ∀ f : Fin 4 → Bool, (∑ j, bit (f j)) = 0 → turn p f = 1 →
      FillsThree g a (layout p f (parity p d))) : Omits g a d := by
  obtain ⟨q,_,hf,ht,hk,hj⟩ := choose_pair p hp d
  obtain ⟨r,W,hr,hL,hw⟩ := h _ hf ht
  have he (x : Fin 3) : (∑ j, (parity (r x) j).toNat) = 2 := by
    simp_rw [hr]
    exact hk _
  refine ⟨fun i => closedCopies (W i) (r i),
    fun i => (hw _).close_connected (positive (he _)),fun i => (hw _).close_even,
    fun i => (hw _).connected,fun i => he _,hL,?_⟩
  intro j
  simpa only [closedCopies,hr,layout] using hj j

/-- All triangles allow an arbitrary omission at the root. -/
theorem TripleRows.omit_edge (h : TripleRows g a 1 0) (d : Fin 4) : Omits g a d := by
  let p : Pattern := (0,false)
  have hp : p.1 < 3 := by decide
  exact omit_of_pair p hp d fun f hf ht => h p hp f hf ht (fun _ => rfl) _

#print axioms TripleRows.omit_edge

#print axioms TripleRows.of_pair

end
end CutParityLaw.Six
