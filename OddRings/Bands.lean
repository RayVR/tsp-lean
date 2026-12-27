import OddRings.Network
import OddRings.Orders

/-!
# A network of parallel triples

In a group of eight blocks the first and last triple use the front.
The seven triples between blocks alternate between back and front.
All three cyclic orders may differ.
-/

namespace RailBridge.OddRing
open Finset Uniform
noncomputable section

open Paired PairRank Branch SixBlock Layers Equiv

variable {I : Type} {p : Fin 3 → Perm I}

abbrev GapEdge (I : Type) := NetEdge I (Fin 7 × Fin 3) (I × Fin 3)
abbrev City (I : Type) := (I × Fin 8) × Site
abbrev BandEdge (I : Type) := NetEdge (I × Fin 8) (Fin 15) (GapEdge I)

def ends (p : Fin 3 → Perm I) : (I × Fin 8) × Hub ≃ GapEdge I × Bool where
  toFun
    | ((i,s),false,j) =>
      Fin.cases (.inr (i,j),false) (fun t => (.inl (i,t,j),true)) s
    | ((i,s),true,j) =>
      Fin.lastCases (.inr ((p j).symm i,j),true) (fun t => (.inl (i,t,j),false)) s
  invFun
    | (.inl (i,t,j),false) => ((i,t.castSucc),true,j)
    | (.inl (i,t,j),true) => ((i,t.succ),false,j)
    | (.inr (i,j),false) => ((i,0),false,j)
    | (.inr (i,j),true) => ((p j i,Fin.last 7),true,j)
  left_inv := by
    rintro ⟨⟨i,s⟩,_|_,j⟩
    · cases s using Fin.cases <;> simp
    cases s using Fin.lastCases <;> simp only [Fin.lastCases_last,Fin.lastCases_castSucc,
      Equiv.apply_symm_apply]
  right_inv := by
    rintro ⟨⟨i,t,j⟩|⟨i,j⟩,_|_⟩ <;> simp only [Fin.cases_succ,Fin.cases_zero,
      Fin.lastCases_last,Fin.lastCases_castSucc,Equiv.symm_apply_apply]

def switchPorts (I : Type) : Perm ((I × Fin 8) × Hub) where
  toFun v := (v.1,v.2.1 ^^ decide (v.1.2.val % 2 = 1),v.2.2)
  invFun v := (v.1,v.2.1 ^^ decide (v.1.2.val % 2 = 1),v.2.2)
  left_inv := by intro v; simp
  right_inv := by intro v; simp

def wiring (p : Fin 3 → Perm I) := (switchPorts I).trans (ends p)

def bands (p : Fin 3 → Perm I) : BandEdge I → City I × City I := links (wiring p)

theorem base_eq (p : Fin 3 → Perm I) :
    baseSix (wiring p) = assembly (sockets p) spanEdge tip := by
  funext e
  rcases e with ⟨i,t,j⟩|⟨i,j⟩ <;> rfl

theorem gap_ends (p : Fin 3 → Perm I) (i : I) (t : Fin 7) (j : Fin 3) :
    bands p (.inr (.inl (i,t,j))) =
      (((i,t.castSucc),portAt (t.val+1) j),((i,t.succ),portAt (t.val+1) j)) := by
  change (((i,t.castSucc),port (true ^^ decide (t.val % 2 = 1),j)),
    ((i,t.succ),port (false ^^ decide ((t.val+1) % 2 = 1),j))) = _
  have h : ∀ t : Fin 7, ∀ j : Fin 3,
      port (true ^^ decide (t.val % 2 = 1),j) = portAt (t.val+1) j ∧
      port (false ^^ decide ((t.val+1)%2 = 1),j) = portAt (t.val+1) j := by decide
  rw [(h t j).1,(h t j).2]

theorem order_ends (p : Fin 3 → Perm I) (i : I) (j : Fin 3) :
    bands p (.inr (.inr (i,j))) = (((i,0),front j),((p j i,7),front j)) := by
  change (((i,0),port (false ^^ decide ((0 : ℕ)%2 = 1),j)),
    ((p j i,Fin.last 7),port (true ^^ decide ((7 : ℕ)%2 = 1),j))) = _
  simp [port]

theorem separate [Nontrivial I] (hp : ∀ j, CyclicOrder (p j)) (v) :
    Function.Injective (fun w => (wiring p (v,w)).1) := by
  classical
  have hl (e : GapEdge I) : (baseSix (wiring p) e).1 ≠ (baseSix (wiring p) e).2 := by
    rw [base_eq]
    rcases e with ⟨i,t,j⟩|⟨i,j⟩
    · simp [assembly,spanEdge,Fin.ext_iff]
    intro h
    have hi : i = p j i := congrArg Prod.fst h
    obtain ⟨u,hu⟩ := exists_ne i
    have he (w : I) : decide (w = i) = decide (p j w = i) := by
      have heq : p j w = i ↔ w = i := by
        calc p j w = i ↔ p j w = p j i := by rw [← hi]
             _ ↔ w = i := (p j).injective.eq_iff
      simp [heq]
    have h' := hp j (fun w => decide (w = i)) he u i
    simp [hu] at h'
  intro w u h
  have he (w : Hub) :
      (wiring p).symm ((wiring p (v,w)).1,(wiring p (v,w)).2) = (v,w) :=
    (wiring p).symm_apply_apply _
  let e := (wiring p (v,u)).1
  have hw := he w
  have hu := he u
  change (wiring p (v,w)).1 = (wiring p (v,u)).1 at h
  rw [h] at hw
  cases h₁ : (wiring p (v,w)).2 <;> cases h₂ : (wiring p (v,u)).2 <;>
    rw [h₁] at hw <;> rw [h₂] at hu
  · exact congrArg Prod.snd (hw.symm.trans hu)
  · exact (hl e ((congrArg Prod.fst hw).trans (congrArg Prod.fst hu).symm)).elim
  · exact (hl e ((congrArg Prod.fst hu).trans (congrArg Prod.fst hw).symm)).elim
  exact congrArg Prod.snd (hw.symm.trans hu)

def bipartition (v : City I) := layer (v.1.2,v.2)

theorem bands_bipartite (p : Fin 3 → Perm I) :
    ∀ e, bipartition (bands p e).1 ≠ bipartition (bands p e).2 := by
  rintro (⟨⟨i,t⟩,e⟩|⟨i,t,j⟩|⟨i,j⟩)
  · change layer (t,(pole e).1) ≠ layer (t,(pole e).2)
    revert t e
    decide
  · rw [gap_ends]
    change layer (t.castSucc,portAt (t.val+1) j) ≠ layer (t.succ,portAt (t.val+1) j)
    revert t j
    decide
  rw [order_ends]
  change layer (0,front j) ≠ layer (7,front j)
  revert j
  decide

#print axioms base_eq
#print axioms separate
#print axioms bands_bipartite

end
end RailBridge.OddRing
