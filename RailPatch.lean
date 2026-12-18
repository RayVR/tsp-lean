import RailPatterns

/-!
# A connected join for each exterior state

Each rail can be a connected graph with the parity of a path between
its two ends. The construction adds the specified copies of the rails
and the rungs.
-/

namespace RailBridge.Join.TwoRails

open Finset

noncomputable section

variable {W D : Bool → Type} [∀ r, Fintype (D r)]
    (g : ∀ r, D r → W r × W r) (a : ∀ r, Bool → W r)

def tip (p : Bool × Bool) : Σ r, W r := ⟨p.1, a p.1 p.2⟩

def contacts (t : Fin 7) (i : Fin (arity t)) := tip a (corner t i)

def patch (t : Fin 7) (bad u : Bool) :
    (Σ r, Fin (rail t u r) × D r) ⊕ (Σ b, Fin (rung t bad u b)) →
      (Σ r, W r) × (Σ r, W r)
  | .inl ⟨r,_,e⟩ => (⟨r, (g r e).1⟩, ⟨r, (g r e).2⟩)
  | .inr ⟨b,_⟩ => (tip a (false,b), tip a (true,b))

theorem arity_pos (t : Fin 7) : 0 < arity t := by unfold arity; split <;> decide

variable (hg : ∀ r, Connected (g r) univ)
    (he : ∀ r (f : W r → ZMod 2),
      (∑ e, (f (g r e).1 + f (g r e).2)) = f (a r false) + f (a r true))

include hg in
private theorem constant_on_rail (t : Fin 7) (bad u : Bool) (f : (Σ r, W r) → ZMod 2)
    (hf : ∀ e, f (patch g a t bad u e).1 = f (patch g a t bad u e).2)
    (r : Bool) (v w : W r) : f ⟨r,v⟩ = f ⟨r,w⟩ := by
  apply finTwoEquiv.injective
  exact hg r (fun x => finTwoEquiv (f ⟨r,x⟩)) (fun e _ => congrArg finTwoEquiv
    (hf (.inl ⟨r, ⟨0, rail_pos t u r⟩, e⟩))) v w

include hg in
private theorem constant_of_rung (t : Fin 7) (bad u : Bool) (h : t ≠ 6 ∨ bad = true)
    (f : (Σ r, W r) → ZMod 2) (hf : ∀ e, f (patch g a t bad u e).1 = f (patch g a t bad u e).2)
    (v w : Σ r, W r) : f v = f w := by
  obtain ⟨b, hb⟩ := rung_pos t bad u h
  have hcross : f ⟨false,a false b⟩ = f ⟨true,a true b⟩ := hf (.inr ⟨b,⟨0,hb⟩⟩)
  have hrow := constant_on_rail g a hg t bad u f hf
  have eq (x : Σ r, W r) : f x = f ⟨true,a true b⟩ := by
    rcases x with ⟨_|_,x⟩
    · exact (hrow false x _).trans hcross
    · exact hrow true x _
  exact (eq v).trans (eq w).symm

include hg he in
theorem patch_attached (t : Fin 7) (bad u : Bool) :
    Attached (patch g a t bad u) (contacts a t) := by
  constructor
  · intro f
    simp only [patch, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp (r : Bool) := he r (fun v => f ⟨r,v⟩)
    simp_rw [hp]
    exact parity t bad u (fun p => f (tip a p))
  · intro f hf hc v
    by_cases h : t ≠ 6 ∨ bad = true
    · exact (constant_of_rung g a hg t bad u h f hf v _).trans (hc ⟨0,arity_pos t⟩)
    push_neg at h
    obtain ⟨rfl, _⟩ := h
    rcases v with ⟨_|_,v⟩
    · exact (constant_on_rail g a hg 6 bad u f hf false v (a false false)).trans (hc (0 : Fin 4))
    · exact (constant_on_rail g a hg 6 bad u f hf true v (a true false)).trans (hc (2 : Fin 4))

include hg in
theorem no_obstruction_of_rung (t : Fin 7) (bad u : Bool) (h : t ≠ 6 ∨ bad = true)
    (s : Fin (arity t) → ZMod 2) :
    ¬ Obstructs (patch g a t bad u) (contacts a t) s := by
  rintro ⟨hz, hn, f, hf, hc⟩
  apply hn
  funext i
  let j : Fin (arity t) := ⟨0,arity_pos t⟩
  exact (hc i).symm.trans ((constant_of_rung g a hg t bad u h f hf _ _).trans
    ((hc j).trans (hz j rfl)))

include hg he in
theorem patch_connected {Y F : Type} [Fintype F] {t : Fin 7}
    {d : F → Y × Y} {b : Fin (arity t) → Y} (hd : Attached d b)
    (bad u : Bool) (hb : Obstructs d b (split t) → bad = true) :
    Connected (edges (patch g a t bad u) (contacts a t) d b) univ := by
  have ha := patch_attached g a hg he t bad u
  apply (connected_iff (arity_pos t) ha hd).mpr
  intro s hs hds
  by_cases h : t ≠ 6 ∨ bad = true
  · exact no_obstruction_of_rung g a hg t bad u h _ hs
  push_neg at h
  obtain ⟨rfl, hbad⟩ := h
  have hh : Obstructs (patch g a 6 bad u) (contacts a 6) (split 6) := by
    refine ⟨?_, ?_, (fun v => if v.1 then 1 else 0), ?_, fun _ => rfl⟩
    · intro i hi
      have hi' : i = (0 : Fin 4) := Fin.ext hi
      rw [hi']
      rfl
    · intro heq
      exact one_ne_zero (α := ZMod 2) (congrFun heq (2 : Fin 4))
    · rintro (⟨r,j,x⟩|⟨w,k⟩)
      · rfl
      · have := k.isLt
        simp [rung, hbad] at this
  have hsame := unique_obstruction (Or.inr rfl) ha _ _ hs hh
  rw [hsame] at hds
  exact hbad (hb hds)

#print axioms patch_attached
#print axioms patch_connected

end
end RailBridge.Join.TwoRails
