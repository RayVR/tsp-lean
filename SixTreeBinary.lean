import SixTreeTours
import PathQuotient

/-!
# Two children and transport of all six rows

A split into two tight children has two internal edges.
Each one is a spanning path. Both cross divisions are available.
-/

namespace CutParityLaw.Six

open Finset RailBridge Bundle PathPair
noncomputable section

section
variable {V W E D : Type} [Fintype E] [Fintype D]
    {g : E → V × V} {a : Fin 4 → V} {h : D → W × W} {b : Fin 4 → W}

theorem Accepts.transfer {p : Pattern} {f : Fin 4 → Bool} (hm : Accepts g a p f)
    (v : V → W) (hv : Function.Surjective v)
    (d : E ≃ D) (hp : ∀ j, v (a j) = b j)
    (hg : ∀ e, ((h (d e)).1 = v (g e).1 ∧ (h (d e)).2 = v (g e).2) ∨
      ((h (d e)).1 = v (g e).2 ∧ (h (d e)).2 = v (g e).1)) :
    Accepts h b p f := by
  obtain ⟨r,H,J,hr,hl,hc,hw⟩ := hm
  exact ⟨r,fun x => H x ∘ d.symm,fun x => J x ∘ d.symm,hr,
    fun e => hl (d.symm e),fun x => connected_transfer (hc x) v hv d hg,
    fun x => (hw x).transfer v hv d hp hg⟩

end

variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}

omit [Fintype B] [DecidableEq B] in
private theorem two_ends (hi : Fintype.card I = 2)
    (hl : ∀ b, (e b).1.1 ≠ (e b).2.1) (b : B) (i : I) :
    (lower e b).1 = i ∨ (lower e b).2 = i := by
  have h : ({(lower e b).1,(lower e b).2} : Finset I) = univ := by
    apply eq_univ_of_card
    rw [card_pair (show (lower e b).1 ≠ (lower e b).2 from hl b),hi]
  have h' : i ∈ ({(lower e b).1,(lower e b).2} : Finset I) := h.symm ▸ mem_univ i
  simpa [eq_comm] using h'

/-- The two possible divisions use one pin at each child.
Both paths can use either of the two internal edges. -/
theorem binary (hi : Fintype.card I = 2) (hu : Function.Bijective (pinList u e))
    (hl : ∀ b, (e b).1.1 ≠ (e b).2.1) :
    ∃ (σ : Equiv.Perm (Fin 4)) (A D : PathPair (u ∘ σ) e),
      A.root.1 = 0 ∧ D.root.1 = 1 := by
  obtain ⟨η,β,ρ,σ,_,hr,_⟩ := Cycle.labels hi hu hl
  have hv := pinList_perm hu σ
  have hc (b : B) : Connected (lower e) {b} := by
    intro f hf i j
    have he := hf b (mem_singleton_self b)
    have h (v : I) : f v = f (lower e b).2 := by
      rcases two_ends hi hl b v with rfl|rfl
      · exact he
      rfl
    exact (h i).trans (h j).symm
  have hcomp : ({β false} : Finset B)ᶜ = {β true} := by
    ext b
    obtain ⟨i,rfl⟩ := β.surjective b
    cases i <;> simp
  have h (k : Fin 4) (hk : k < 2) :
      ∃ A : PathPair (u ∘ σ) e, A.root = (k,false) := by
    let T := ({β false} : Finset B)
    obtain ⟨c,hp,hb⟩ := PathPair.assign hv (parity (k,false)) T
    have hother : Connected (lower e) Tᶜ := hcomp.symm ▸ hc (β true)
    suffices hz : ∀ i, outside (u ∘ σ) (parity (k,false)) i + hit (lower e) T i = 0 by
      obtain ⟨A,hA,_⟩ := of_bits hv hi.ge (k,false) (show k < 3 by omega)
        (hc (β false)) hother c hp hb hz
      exact ⟨A,hA⟩
    intro i
    have hmem : β false ∈ Paired.star (lower e) i := by
      have hn : (lower e (β false)).1 ≠ (lower e (β false)).2 := hl _
      rw [Paired.star,mem_filter]
      refine ⟨mem_univ _,?_⟩
      rcases two_ends hi hl (β false) i with rfl|rfl <;> simp [hn,Ne.symm hn]
    have ht : hit (lower e) T i = 1 := by
      simp [hit,T,hmem]
    rw [ht]
    obtain ⟨v,rfl⟩ := η.surjective i
    simp only [outside,Function.comp_apply,hr,EmbeddingLike.apply_eq_iff_eq]
    have hs : ∀ k : Fin 4, k < 2 → ∀ v : Fin 2,
        (∑ j, if (Cycle.ends j).1 = v then bit (parity (k,false) j) else 0) + 1 = 0 := by
      simp only [Fin.sum_univ_four]
      decide
    exact hs k hk v
  obtain ⟨A,hA⟩ := h 0 (by decide)
  obtain ⟨D,hD⟩ := h 1 (by decide)
  exact ⟨σ,A,D,congrArg Prod.fst hA,congrArg Prod.fst hD⟩

#print axioms binary

end
end CutParityLaw.Six
