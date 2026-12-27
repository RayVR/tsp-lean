import TurnJoins.Cores

/-!
# Contracted graphs with loops

Contraction keeps the original edge names. Remove the loops for
the estimate at a single piece and give them a constant bit on return.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {W : Type} [Fintype W] [DecidableEq W]

abbrev live (g : E → V × V) := {e : E // (g e).1 ≠ (g e).2}

abbrev trim (g : E → V × V) (e : live g) := g e.val

omit [Fintype V] [DecidableEq E] in
theorem live_star (v : V) (d : live g) : d ∈ star (trim g) v ↔ d.val ∈ star g v := by
  simp [Paired.star,trim]

omit [Fintype V] in
theorem trim_star (hX : ∀ v, (X ∩ star g v).card = 2) (v : V) :
    (X.subtype (fun e => (g e).1 ≠ (g e).2) ∩ star (trim g) v).card = 2 := by
  rw [← hX v,← card_image_of_injective _ (@Subtype.val_injective E fun e => (g e).1 ≠ (g e).2)]
  congr 1
  ext e
  simp only [mem_image,mem_inter,mem_subtype]
  constructor
  · rintro ⟨d,⟨hd,he⟩,rfl⟩
    exact ⟨hd,(live_star v d).mp he⟩
  rintro ⟨hd,he⟩
  exact ⟨⟨e,nonloop_of_mem_star he⟩,⟨hd,(live_star _ _).mpr he⟩,rfl⟩

omit [Fintype V] in
private theorem rank_ext [Nonempty W] {a : E → W × W}
    (hc : Connected a univ) (hc' : Connected (fun e : live g => a e.val) univ)
    (x : live g → Bool) (b : Bool) (P : Finset E) :
    repairRank a (color (extendEdges g x) b) P ≤
      repairRank (fun e : live g => a e.val) (color x b) (P.subtype fun e => (g e).1 ≠ (g e).2) := by
  obtain ⟨f,hf,he⟩ := repair_rank_labels hc (color (extendEdges g x) b) P
  rw [← he]
  refine labels_le_repair_rank hc' f fun d hd => hf d.val ?_
  simpa [color,extendEdges,d.property] using hd

omit [Fintype V] in
theorem TurnList.extend {J : Type} [Fintype J] {m : ℕ} {x : J → live g → Bool}
    (ht : TurnList (trim g) (X.subtype fun e => (g e).1 ≠ (g e).2) m x) :
    TurnList g X m (fun j => extendEdges g (x j)) := by
  refine ⟨ht.pos,ht.size,fun j => parity_ext (ht.even j),?_⟩
  intro v d hd e he hne
  let u : live g := ⟨d,nonloop_of_mem_star hd⟩
  let w : live g := ⟨e,nonloop_of_mem_star he⟩
  have hh := ht.counts v u ((live_star _ _).mpr hd) w ((live_star _ _).mpr he)
    (fun h => hne (congrArg Subtype.val h))
  simpa [u,w,extendEdges,nonloop_of_mem_star hd,nonloop_of_mem_star he] using hh

omit [Fintype V] in
theorem FitsTurns.extend [Nonempty W] {a : E → W × W}
    (hc : Connected a univ) (hc' : Connected (fun e : live g => a e.val) univ)
    (h : FitsTurns (trim g) (X.subtype fun e => (g e).1 ≠ (g e).2) (fun e => a e.val)) :
    FitsTurns g X a := by
  obtain ⟨J,_,m,x,ht,hp⟩ := h
  refine ⟨J,inferInstance,m,fun j => extendEdges g (x j),
    ht.extend,?_⟩
  intro P
  have h₀ : (P.subtype fun e => (g e).1 ≠ (g e).2).card ≤ P.card :=
    card_le_card_of_injOn Subtype.val (fun _ h => mem_subtype.mp h) Subtype.val_injective.injOn
  exact (sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun b _ =>
    rank_ext hc hc' (x j) b P).trans ((hp _).trans (Nat.mul_le_mul_left _ h₀))

theorem trim_cut (hw : Ten.CutBound g) : Ten.CutBound (trim g) := by
  intro f k hk hk' hs
  unfold trim
  rw [boundary_trim]
  exact hw f k hk hk' hs

theorem trim_two (hX : ∀ v, (X ∩ star g v).card = 2) :
    Two (trim g) (X.subtype fun e => (g e).1 ≠ (g e).2) :=
  Ten.regular_two (fun e => e.property) (trim_star hX)

#print axioms FitsTurns.extend

end
end RailBridge.FactorSwap
