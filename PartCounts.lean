import PartTriple

/-!
# Pair deficits on a common partition

A pair label is constant on each part and along each edge of the pair.
Its deficit is the number of labels minus one.
-/

namespace RailBridge.PairRank
open Finset
noncomputable section

variable {V E I T : Type} [Fintype V] [DecidableEq T] {g : E → V × V}
    {l : V → I} {A B C D : Finset E}

/-- Count the required connections between labels. -/
def deficit (a : V → T) := (univ.image a).card - 1

/-- The labels respect the edge set and the partition. -/
def Respects (g : E → V × V) (l : V → I) (S : Finset E) (a : V → T) : Prop :=
  Flat g S a ∧ ∀ v w, l v = l w → a v = a w

theorem lift_labels {S : Finset E} (hl : Function.Surjective l)
    {a : V → T} (h : Respects g l S a) :
    ∃ p : I → ↥(univ.image a), Function.Surjective p ∧ Flat g S (p ∘ l) := by
  let p (i : I) : ↥(univ.image a) :=
    ⟨a (Function.surjInv hl i),mem_image_of_mem a (mem_univ _)⟩
  have he (v : V) : (p (l v)).val = a v :=
    h.2 _ _ (Function.surjInv_eq hl (l v))
  refine ⟨p,?_,?_⟩
  · rintro ⟨_,ht⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp ht
    exact ⟨l v,Subtype.ext (he v)⟩
  · intro e he'
    exact Subtype.ext ((he _).trans ((h.1 e he').trans (he _).symm))

variable [Fintype I] [DecidableEq I] [DecidableEq E]

/-- Three label spaces give three deficits and two constant relations. -/
theorem three_deficits (u : V) (hl : Function.Surjective l)
    (hA : EvenParts g A) (hB : EvenParts g B) (hC : EvenParts g C)
    (hconn : Connected g (A ∪ B ∪ C)) {a b c : V → T}
    (ha : Respects g l (B ∪ C) a) (hb : Respects g l (A ∪ C) b)
    (hc : Respects g l (A ∪ B) c) :
    2 * (deficit a + deficit b + deficit c) + 2 ≤ Fintype.card I + evenCount l := by
  obtain ⟨p,hp,fp⟩ := lift_labels hl ha
  obtain ⟨q,hq,fq⟩ := lift_labels hl hb
  obtain ⟨r,hr,fr⟩ := lift_labels hl hc
  have h := triple u l hl hA hB hC hconn p q r hp hq hr fp fq fr ⊥
    (fun x hx i _ => by rw [show x = 0 from hx]; rfl)
  rw [inf_bot_eq] at h
  simp at h
  have pos (d : V → T) : 0 < (univ.image d).card :=
    card_pos.mpr ⟨d u,mem_image_of_mem d (mem_univ u)⟩
  unfold deficit
  have := pos a
  have := pos b
  have := pos c
  omega

/-- Each pair occurs in two of the four triples. -/
theorem six_deficits (u : V) (hl : Function.Surjective l)
    (hA : EvenParts g A) (hB : EvenParts g B) (hC : EvenParts g C) (hD : EvenParts g D)
    (abc : Connected g (A ∪ B ∪ C)) (abd : Connected g (A ∪ B ∪ D))
    (acd : Connected g (A ∪ C ∪ D)) (bcd : Connected g (B ∪ C ∪ D))
    {ab ac ad bc bd cd : V → T}
    (hab : Respects g l (A ∪ B) ab) (hac : Respects g l (A ∪ C) ac)
    (had : Respects g l (A ∪ D) ad) (hbc : Respects g l (B ∪ C) bc)
    (hbd : Respects g l (B ∪ D) bd) (hcd : Respects g l (C ∪ D) cd) :
    deficit ab + deficit cd + (deficit ac + deficit bd) + (deficit ad + deficit bc) + 2 ≤
      Fintype.card I + evenCount l := by
  have h₁ := three_deficits u hl hA hB hC abc hbc hac hab
  have h₂ := three_deficits u hl hA hB hD abd hbd had hab
  have h₃ := three_deficits u hl hA hC hD acd hcd had hac
  have h₄ := three_deficits u hl hB hC hD bcd hcd hbd hbc
  omega

#print axioms three_deficits
#print axioms six_deficits
end
end RailBridge.PairRank
