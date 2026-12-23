import Prescribed.FanCore

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
private theorem touch_connected (g : E → V × V) {U : Finset V}
    (hU : U.Nonempty) (hc : Joins g univ U) :
    (show SimpleGraph {v : V // v ∈ U} from
      { Adj := fun v w ↦ Touch g v w
        symm := fun _ _ h ↦ Touch.symm h
        loopless := fun _ h ↦ h.1 rfl }).Connected := by
  let G : SimpleGraph {v : V // v ∈ U} :=
    { Adj := fun v w ↦ Touch g v w
      symm := fun _ _ h ↦ Touch.symm h
      loopless := fun _ h ↦ h.1 rfl }
  have hnonempty : Nonempty {v : V // v ∈ U} := by
    obtain ⟨v, hv⟩ := hU
    exact ⟨⟨v, hv⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro a b
  let f : V → Bool := fun v ↦
    if hv : v ∈ U then decide (G.Reachable a ⟨v, hv⟩) else false
  have hedge : ∀ e ∈ univ ∩ inside g U, f (g e).1 = f (g e).2 := by
    intro e he
    obtain ⟨h₁U, h₂U⟩ := mem_inside.mp (mem_inter.mp he).2
    by_cases hEq : (g e).1 = (g e).2
    · rw [hEq]
    have hadj : G.Adj ⟨(g e).1, h₁U⟩ ⟨(g e).2, h₂U⟩ := Touch.ends e hEq
    have hreach : G.Reachable a ⟨(g e).1, h₁U⟩ ↔
        G.Reachable a ⟨(g e).2, h₂U⟩ := by
      constructor
      · intro hr
        exact hr.trans hadj.reachable
      · intro hr
        exact hr.trans hadj.symm.reachable
    simp only [f, dif_pos h₁U, dif_pos h₂U]
    exact decide_eq_decide.mpr hreach
  have hab := hc a a.property b b.property f hedge
  have ha : f a = true := by
    simp [f, a.property, G, SimpleGraph.Reachable.rfl]
  have hb : f b = true := hab.symm.trans ha
  simpa [f, b.property, G] using hb

theorem route_or_cut (g : E → V × V) {U : Finset V} {s u p : V}
    (hs : s ∈ U) (hu : u ∈ U) (hp : p ∈ U) (hsp : s ≠ p)
    (hc : Joins g univ U) :
    (∃ l : List V, l.Nodup ∧ l.Chain' (Touch g) ∧ l.head? = some s ∧
      l.getLast? = some p ∧ u ∈ l ∧ ∀ v ∈ l, v ∈ U) ∨
      ∃ z ∈ U, ∃ C : Finset V, C ⊆ U ∧ u ∈ C ∧ z ∉ C ∧ s ∉ C ∧ p ∉ C ∧
        ∀ v ∈ C, ∀ w ∈ U, Touch g v w → w ∈ C ∨ w = z := by
  have _cardV : 0 ≤ Fintype.card V := Nat.zero_le _
  let G : SimpleGraph {v : V // v ∈ U} :=
    { Adj := fun v w ↦ Touch g v w
      symm := fun _ _ h ↦ Touch.symm h
      loopless := fun _ h ↦ h.1 rfl }
  have hG : G.Connected := by
    simpa only [G] using touch_connected g ⟨s, hs⟩ hc
  have _hsp : (⟨s, hs⟩ : {v : V // v ∈ U}) ≠ ⟨p, hp⟩ := by
    intro h
    exact hsp (congrArg Subtype.val h)
  rcases graph_route_or_cut G hG (s := ⟨s, hs⟩) (u := ⟨u, hu⟩) (p := ⟨p, hp⟩) with
    hroute | hcut
  · left
    obtain ⟨l, hl, hedge, hhead, hlast, hul⟩ := hroute
    let L := l.map Subtype.val
    refine ⟨L, hl.map Subtype.val_injective, ?_, ?_, ?_, ?_, ?_⟩
    · exact (List.chain'_map Subtype.val).2 (hedge.imp fun _ _ h ↦ h)
    · change (l.map Subtype.val).head? = some s
      rw [List.head?_map, hhead]
      rfl
    · change (l.map Subtype.val).getLast? = some p
      rw [← List.head?_reverse, ← List.map_reverse, List.head?_map,
        List.head?_reverse, hlast]
      rfl
    · exact List.mem_map.mpr ⟨⟨u, hu⟩, hul, rfl⟩
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact w.property
  · right
    obtain ⟨z, C, huC, hzC, hsC, hpC, hclosed⟩ := hcut
    let D : Finset V := C.image Subtype.val
    refine ⟨z, z.property, D, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨w, hw, hwv⟩ := mem_image.mp hv
      exact hwv ▸ w.property
    · exact mem_image.mpr ⟨⟨u, hu⟩, huC, rfl⟩
    · intro hz
      obtain ⟨w, hw, hwz⟩ := mem_image.mp hz
      have heq : w = z := Subtype.ext hwz
      exact hzC (heq ▸ hw)
    · intro hsD
      obtain ⟨w, hw, hws⟩ := mem_image.mp hsD
      have heq : w = ⟨s, hs⟩ := Subtype.ext hws
      exact hsC (heq ▸ hw)
    · intro hpD
      obtain ⟨w, hw, hwp⟩ := mem_image.mp hpD
      have heq : w = ⟨p, hp⟩ := Subtype.ext hwp
      exact hpC (heq ▸ hw)
    · intro v hv w hwU hvw
      obtain ⟨v', hv'C, hv'v⟩ := mem_image.mp hv
      have hvw' : G.Adj v' ⟨w, hwU⟩ := by
        change Touch g v' w
        simpa [hv'v] using hvw
      have h := hclosed v' hv'C ⟨w, hwU⟩ hvw'
      rcases h with hwC | hwz
      · exact Or.inl (mem_image.mpr ⟨⟨w, hwU⟩, hwC, rfl⟩)
      · exact Or.inr (congrArg Subtype.val hwz)

#print axioms route_or_cut

end
end RailBridge.Paired
