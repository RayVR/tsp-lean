import RoleTable
import FiniteScan

/-!
# A matrix scan that returns tour incidence

A middle port accepts the adjacent ports of its own block.
An external port accepts a permitted successor with the specified role.
-/

namespace XorTour
open XorExpansion TripleMetric OrderedCycle SelectedCutTours
variable {n : ℕ} [NeZero n] (P : Ports n) (b : Eqn n → Bool)

private theorem accept_step (u : Node n) :
    Arc P b u (step P (fun _ => false) (fun _ => false) u) ∨
    shortcut u (step P (fun _ => false) (fun _ => false) u) := by
  rcases zero_step_support P b u with h|⟨i,_,he⟩
  · exact Or.inl h
  · exact Or.inr ⟨i,(false,false),label (some 2),(Prod.mk.inj he).1,(Prod.mk.inj he).2⟩

theorem scan_iff (u v : City (Node n)) :
    let f := tripleKey (key P (fun _ => false) (fun _ => false))
    selected (table P b u v) = true ↔ OrderedCycle.next f u v ∨ OrderedCycle.next f v u := by
  let z := fun _ : Eqn n => false
  let x₀ := fun _ : Var n => false
  intro f
  have hb : 2 ≤ Fintype.card (Node n) := (by decide : 2 ≤ 3).trans node_size
  have hn (i j : City (Node n)) : OrderedCycle.next f i j ↔
      (i.1 = j.1 ∧ i.2.val+1 = j.2.val) ∨
      (i.2 = 2 ∧ j.2 = 0 ∧ j.1 = step P z x₀ i.1) := by
    rw [show f = tripleKey (key P z x₀) from rfl,triple_next_iff hb _ (key_inj _ _ _),next_iff]
  have hs (i j : City (Node n)) (h : OrderedCycle.next f i j) :
      selected (table P b i j) = true := by
    rcases (hn i j).mp h with ⟨he,hj⟩|⟨hi,hj,he⟩
    · apply selected_internal P b
      exact ⟨he,by omega⟩
    · apply (selected_external P b hi hj).mpr
      rw [he]
      exact ⟨accept_step P b i.1,rfl⟩
  have he (i j : City (Node n)) (hi : i.2 = 2) (hj : j.2 = 0)
      (h : selected (table P b i j) = true) : OrderedCycle.next f i j := by
    obtain ⟨ha,ht⟩ := (selected_external P b hi hj).mp h
    exact (hn i j).mpr (.inr ⟨hi,hj,target_unique P b _ _ ha ht⟩)
  constructor
  · intro h
    have ht : internal u v ∨ (u.2 = 2 ∧ v.2 = 0) ∨ (v.2 = 2 ∧ u.2 = 0) := by
      rcases ((selected_iff P b u v).mp h).2.1 with (h|h|h)|(h|h|h)
      all_goals first | exact .inl h | exact .inr (.inl ⟨h.1,h.2.1⟩) | exact .inr (.inr ⟨h.1,h.2.1⟩)
    rcases ht with ⟨h₁,h₂⟩|⟨hu,hv⟩|⟨hv,hu⟩
    · by_cases hlt : u.2.val+1 = v.2.val
      · exact .inl ((hn u v).mpr (.inl ⟨h₁,hlt⟩))
      · exact .inr ((hn v u).mpr (.inl ⟨h₁.symm,by omega⟩))
    · exact .inl (he u v hu hv h)
    · rw [table_symm] at h
      exact .inr (he v u hv hu h)
  · rintro (h|h)
    · exact hs u v h
    · rw [table_symm]
      exact hs v u h

def decode (m : Fin 65536) : Fin 65536 := if selected m.val then 1 else 0

noncomputable def entry (z : City (Node n) × City (Node n)) : Fin 65536 :=
  ⟨table P b z.1 z.2, table_lt P b _ _⟩

def incidence {V : Type} [DecidableEq V] (a : V) (l : List V) (z : V × V) : Fin 65536 :=
  if z ∈ arcs a l a ∨ z.swap ∈ arcs a l a then 1 else 0

/-- The machine gives one bit for each cost entry in the input order. -/
theorem run_entries {a : City (Node n)} {l : List (City (Node n))}
    (ht : ∀ u v, (u,v) ∈ arcs a l a ↔
      OrderedCycle.next (tripleKey (key P (fun _ => false) (fun _ => false))) u v)
    (pairs : List (City (Node n) × City (Node n))) :
    let data := pairs.map (entry P b)
    let bits := pairs.map (incidence a l)
    (FiniteScan.tick decode)^[2 * pairs.length + 2] (some (Turing.TM2.init 0 data)) =
      some (FiniteScan.terminal bits) ∧
    FiniteScan.tick decode (some (FiniteScan.terminal bits)) = none := by
  have h : decode ∘ entry P b = incidence a l := by
    funext ⟨u,v⟩
    simp only [Function.comp_apply,decode,entry,incidence,Prod.swap]
    have h₁ : selected (table P b u v) = true ↔ (u,v) ∈ arcs a l a ∨ (v,u) ∈ arcs a l a := by
      rw [ht,ht]
      exact scan_iff P b u v
    split <;> rename_i hh
    · rw [if_pos (h₁.mp hh)]
    · rw [if_neg (mt h₁.mpr hh)]
  simpa only [List.length_map,List.map_map,h] using FiniteScan.run decode (pairs.map (entry P b))

#print axioms scan_iff
#print axioms run_entries
end XorTour
