import TripleLines.Expanders

/-!
# Eight odd blocks between three pairs of pins

In one block the first five cities form the larger class.
The first three have a link on one side. The next three have a link
on the other side. Reverse the block on each second visit.
-/

namespace RailBridge.OddRing
open Finset Uniform
noncomputable section

open Paired PairRank

abbrev Site := Fin 9
abbrev Town := Fin 8 × Site
abbrev Route := Fin 8 × Fin 15 ⊕ Fin 7 × Fin 3
abbrev Wire (E : Type) := E ⊕ Fin 3 × Bool ⊕ Route

def pole : Fin 15 → Site × Site :=
  ![(0,5), (0,7), (0,8), (1,5), (1,6), (1,8), (2,5), (2,6), (2,7),
    (3,6), (3,7), (3,8), (4,6), (4,7), (4,8)]

def front (j : Fin 3) : Site := ⟨j.val,by omega⟩
def back (j : Fin 3) : Site := ⟨j.val+3,by omega⟩
def portAt (n : ℕ) := if n % 2 = 0 then front else back

def road : Route → Town × Town
  | .inl (i,e) => ((i,(pole e).1),(i,(pole e).2))
  | .inr (i,j) => ((i.castSucc,portAt (i.val+1) j),(i.succ,portAt (i.val+1) j))

def pins (j : Fin 3) : Town × Town := ((0,front j),(7,front j))

def layer (u : Town) : Bool := decide (u.1.val % 2 = 0) ^^ decide (5 ≤ u.2.val)

variable {V E : Type}

def ring (g : E ⊕ Fin 3 → V × V) : Wire E → (V ⊕ Town) × (V ⊕ Town) :=
  extend g road pins

theorem bipartite (z : V → Bool) {g : E ⊕ Fin 3 → V × V}
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) (ht : ∀ j, z (g (.inr j)).1 = false) :
    ∀ e, Sum.elim z layer (ring g e).1 ≠ Sum.elim z layer (ring g e).2 := by
  have h : ∀ e, layer (road e).1 ≠ layer (road e).2 := by
    rintro (⟨i,e⟩|⟨i,j⟩)
    · have hp : ∀ e, (pole e).1.val < 5 ∧ 5 ≤ (pole e).2.val := by decide
      simp [road,layer,not_le.mpr (hp e).1,(hp e).2]
    · revert i j
      decide
  have h₀ : ∀ j, layer (pins j).1 = true := by decide
  have h₁ : ∀ j, layer (pins j).2 = false := by decide
  rintro (e|⟨j,_|_⟩|e)
  · exact hz _
  · change z (g (.inr j)).1 ≠ layer (pins j).1
    rw [ht,h₀]
    decide
  · change z (g (.inr j)).2 ≠ layer (pins j).2
    rw [h₁,← ht j]
    exact (hz _).symm
  · exact h e

theorem simple {g : E ⊕ Fin 3 → V × V}
    (hi : Function.Injective (fun e => s((g e).1,(g e).2))) :
    Function.Injective (fun e => s((ring g e).1,(ring g e).2)) := by
  have hpin : Function.Injective (fun t : Fin 3 × Bool => side (pins t.1) t.2) := by
    intro a b
    revert a b
    decide
  have hin : Function.Injective (fun e => s((pole e).1,(pole e).2)) := by
    intro a b
    revert a b
    decide
  have hp (n : ℕ) : Function.Injective (portAt n) := by
    unfold portAt
    split <;> intro i j <;> simp [front,back,Fin.ext_iff]
  rintro (e|u|e) (f|v|f) h
  · exact congrArg Sum.inl (Sum.inl.inj (hi (a₁ := Sum.inl e) (a₂ := Sum.inl f)
      (Sym2.eq_iff.mpr (by simpa [Sym2.eq_iff,ring,extend] using h))))
  · simp [ring,extend,Sym2.eq_iff] at h
  · simp [ring,extend,Sym2.eq_iff] at h
  · simp [ring,extend,Sym2.eq_iff] at h
  · simp [ring,extend,Sym2.eq_iff] at h
    rw [hpin h.2]
  · simp [ring,extend,Sym2.eq_iff] at h
  · simp [ring,extend,Sym2.eq_iff] at h
  · simp [ring,extend,Sym2.eq_iff] at h
  · simp [ring,extend,Sym2.eq_iff] at h
    rcases e with ⟨i,e⟩|⟨i,j⟩ <;> rcases f with ⟨l,f⟩|⟨l,m⟩ <;> simp only [road,Prod.mk.injEq] at h
    · have h₁ : i = l := by tauto
      have h₂ : e = f := hin (Sym2.eq_iff.mpr (by tauto))
      rw [h₁,h₂]
    · simp only [Fin.ext_iff,Fin.coe_castSucc,Fin.val_succ] at h
      omega
    · simp only [Fin.ext_iff,Fin.coe_castSucc,Fin.val_succ] at h
      omega
    · rcases h with h|h
      · have hi : i = l := Fin.castSucc_injective _ h.1.1
        subst l
        have hj : j = m := hp _ h.1.2
        rw [hj]
      · simp only [Fin.ext_iff,Fin.coe_castSucc,Fin.val_succ] at h
        omega

#print axioms bipartite
#print axioms simple

end
end RailBridge.OddRing
