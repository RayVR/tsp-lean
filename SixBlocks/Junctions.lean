import SixBlocks.Differences
import SixBlocks.HalfEdges
import SixBlocks.Varied

/-!
# Two links through one new city

The index set D gives the unchanged links. Each index in K gives two
links through a common new city. They can start at any two ports
of a common vertex of the directed quotient.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank FractionalCuts TSPRealTours

variable {B D K : Type} [Fintype B] [Fintype D] [Fintype K] {W F : B → Type}
    [∀ i, Fintype (W i)] [∀ i, Fintype (F i)]
    {a : B × Hub ≃ (D ⊕ K × Bool) × Bool} {d : ∀ i, F i → W i × W i} {t : ∀ i, Hub → W i}
    {k m : B → ℕ} {T : ∀ i, Fin (m i) → Fin 3 → F i}

def junctions (a : B × Hub ≃ (D ⊕ K × Bool) × Bool)
    (d : ∀ i, F i → W i × W i) (t : ∀ i, Hub → W i) :=
  pinch (varied a d t ∘ Equiv.sumAssoc (Sigma F) D (K × Bool))

omit [Fintype B] [Fintype D] [Fintype K] [∀ i, Fintype (W i)] [∀ i, Fintype (F i)] in
theorem junctions_loopless (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (hl : ∀ i e, (d i e).1 ≠ (d i e).2) (t : ∀ i, Hub → W i) :
    ∀ e, (junctions a d t e).1 ≠ (junctions a d t e).2 :=
  pinch_loopless (fun _ => varied_loopless hd hl t _)

theorem junctions_regular [∀ i, DecidableEq (W i)]
    (a : B × Hub ≃ (D ⊕ K × Bool) × Bool)
    (hr : ∀ i v, incidences (d i) (t i) (fun _ => true) (fun _ => true) true v = 4)
    (f : Sigma W ⊕ K → ℕ) :
    (∑ e, (f (junctions a d t e).1 + f (junctions a d t e).2)) = 4 * ∑ v, f v := by
  apply pinch_regular
  intro q
  exact (Equiv.sum_comp (Equiv.sumAssoc (Sigma F) D (K × Bool))
    (fun e => q (varied a d t e).1 + q (varied a d t e).2)).trans (varied_regular a hr q)

variable [DecidableEq B] [DecidableEq D] [DecidableEq K] [∀ i, DecidableEq (F i)]

omit [∀ i, Fintype (W i)] in
theorem junction_rows {n : ℕ} {x : Fin n → D ⊕ K × Bool → Bool}
    (hx : ∀ j b, Connected (baseSix a) (color (x j) b) ∧ EvenState (baseSix a) (color (x j) b))
    (hs : ∀ i j, ∃ b, (color (atPorts a (x j) i) b).card = 2)
    (ha : ∀ u, (univ.filter fun j => x j (.inr (u,false)) = x j (.inr (u,true))).card ≤ 4)
    (hc : ∀ i, Choices (d i) (t i) (k i) (T i))
    (P : ∀ i, Finset (F i)) (hk : ∀ i, n + (P i).card ≤ k i) :
    ∃ p Z, Repaired (k := n) (junctions a d t) p Z ∧
      (∀ e : D, copies Z (.inl (.inr e)) = 0) ∧
      (∀ i e, e ∈ P i → copies Z (.inl (.inl ⟨i,e⟩)) = 0) ∧
      (∀ j i v, PathSubtour.Nonconstant (fun s => p j (.inl (.inl ⟨i,T i v s⟩)))) ∧
      (∀ j e, p j (.inl (.inr e)) = x j (.inl e)) ∧
      ∀ j u b, p j (.inr (u,b)) = x j (.inr u) := by
  have h : Repaired (baseSix a) x (fun _ => ∅) :=
    ⟨fun j b => (hx j b).2,fun j => by simpa using (hx j.1 j.2).1,fun _ => by simp [copies]⟩
  obtain ⟨y,L,hy,he,hm,hz,hP⟩ := h.expand hs hc P hk
  let q := Equiv.sumAssoc (Sigma F) D (K × Bool)
  let G j := univ.filter fun e => q e ∈ L j
  have h₀ (e) : copies G e = copies L (q e) := by simp [copies,G]
  have hl (e) : copies L (.inr e) = 0 := (hz e).trans (by simp [copies])
  have hb (u) : (missed (fun j => y j ∘ q) G u).card ≤ (univ : Finset (Bool × Bool)).card := by
    refine (missed_le _ _ _).trans ?_
    change (univ.filter fun j => y j (.inr (.inr (u,false))) = y j (.inr (.inr (u,true)))).card ≤ _
    simpa only [he,card_univ,Fintype.card_prod,Fintype.card_bool] using ha u
  obtain ⟨Z,hZ,hD,_⟩ := (hy.reindex q).pinch (fun _ => univ)
    (fun i t _ _ => (h₀ (.inr (i,t))).trans (hl _)) hb
  refine ⟨_,Z,hZ,fun e => (hD _).trans ((h₀ _).trans (hl (.inl e))),
    fun i e h' => (hD _).trans ((h₀ _).trans (hP i e h')),hm,
    fun j e => he j (.inl e),fun j u _ => he j (.inr u)⟩

#print axioms junctions_loopless
#print axioms junctions_regular
#print axioms junction_rows

end
end RailBridge.SixBlock
