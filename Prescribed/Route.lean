import Prescribed.Corridor
import Prescribed.Fan

/-!
# Routing through one of two external vertices

Opposite cut blockages cannot prevent the two routing alternatives.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- One routing alternative includes a neighbor of the other external vertex. -/
theorem route_pair (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (U : Finset V) (s p q b : V) (hu : Joins g univ U) (hs : s ∈ U)
    (hpU : p ∉ U) (hqU : q ∉ U) (hbU : b ∉ U)
    (hpq : p ≠ q) (hpb : p ≠ b) (hqb : q ≠ b)
    (hp : (star g p ∩ border g U).card ≤ 2)
    (hq : (star g q ∩ border g U).card ≤ 2)
    (hb : (star g b ∩ border g (U.erase s)).card ≤ 2)
    (hex : ∀ u ∈ U, u ≠ s → ∀ v, Touch g u v →
      v ∈ U ∨ v = p ∨ v = q ∨ v = b)
    (htp : ∃ u ∈ U, Touch g p u) (htq : ∃ v ∈ U, Touch g q v)
    (hpqT : ¬ Touch g p q) :
    ∃ a w, ({a, w} : Finset V) = {p, q} ∧
      ∃ l : List V, l.Nodup ∧ l.Chain' (Touch g) ∧ l.head? = some s ∧
        l.getLast? = some a ∧ (∀ v ∈ l, v ∈ insert a U) ∧
        ∃ u ∈ l, u ∈ U ∧ Touch g w u := by
  classical
  have htry (a w u : V) (haU : a ∉ U) (hwU : w ∉ U)
      (hua : u ∈ U) (hwu : Touch g w u) (hta : ∃ x ∈ U, Touch g a x)
      (haw : ¬ Touch g a w) :
      (∃ l : List V, l.Nodup ∧ l.Chain' (Touch g) ∧ l.head? = some s ∧
        l.getLast? = some a ∧ (∀ v ∈ l, v ∈ insert a U) ∧
        ∃ x ∈ l, x ∈ U ∧ Touch g w x) ∨ Pocket g U s w a := by
    obtain ⟨x, hxU, hax⟩ := hta
    have hjoin : Joins g univ (insert a U) :=
      joins_insert_of_touch hu hxU hax
    have hsa : s ≠ a := by
      intro h
      exact haU (h ▸ hs)
    rcases route_or_cut g (U := insert a U) (s := s) (u := u) (p := a)
        (mem_insert_of_mem hs) (mem_insert_of_mem hua) (mem_insert_self a U) hsa hjoin with
      hroute | hcut
    · left
      obtain ⟨l, hnodup, hchain, hhead, hlast, hul, hstay⟩ := hroute
      exact ⟨l, hnodup, hchain, hhead, hlast, hstay, u, hul, hua, hwu⟩
    · right
      obtain ⟨z, hzI, C, hCI, huC, hzC, hsC, haC, hclose⟩ := hcut
      have hCU : C ⊆ U := by
        intro v hv
        rcases mem_insert.mp (hCI hv) with rfl | hvU
        · exact (haC hv).elim
        · exact hvU
      have hza : z ≠ a := by
        intro hza
        have hflat : ∀ e ∈ univ ∩ inside g U,
            decide ((g e).1 ∈ C) = decide ((g e).2 ∈ C) := by
          intro e he
          obtain ⟨h1U, h2U⟩ := mem_inside.mp (mem_inter.mp he).2
          by_cases h1C : (g e).1 ∈ C
          · have ht := hclose (g e).1 h1C (g e).2 (mem_insert_of_mem h2U)
                (Touch.ends e (hl e))
            rcases ht with h2C | h2a
            · simp [h1C, h2C]
            · exact (haU (hza ▸ (h2a ▸ h2U))).elim
          · by_cases h2C : (g e).2 ∈ C
            · have ht := hclose (g e).2 h2C (g e).1 (mem_insert_of_mem h1U)
                  (Touch.ends e (hl e)).symm
              rcases ht with h1C' | h1a
              · exact (h1C h1C').elim
              · exact (haU (hza ▸ (h1a ▸ h1U))).elim
            · simp [h1C, h2C]
        have heq := hu u hua s hs (fun v ↦ decide (v ∈ C)) hflat
        simp [huC, hsC] at heq
      have hzU : z ∈ U := by
        rcases mem_insert.mp hzI with hza' | hzU
        · exact (hza hza').elim
        · exact hzU
      have hnotouch : ∀ v ∈ C, ¬ Touch g v a := by
        intro v hvC hva
        rcases hclose v hvC a (mem_insert_self a U) hva with haC' | hza'
        · exact haC haC'
        · exact hza hza'.symm
      refine ⟨z, hzU, C, hCU, hsC, hzC, ?_, hnotouch, ?_⟩
      · exact ⟨u, huC, hwu.symm⟩
      · intro v hvC x hxU hvx
        exact hclose v hvC x (mem_insert_of_mem hxU) hvx
  obtain ⟨uq, huqU, hquq⟩ := htq
  obtain ⟨up, hupU, hpup⟩ := htp
  have hfirst := htry p q uq hpU hqU huqU hquq ⟨up, hupU, hpup⟩ hpqT
  have hpqT' : ¬ Touch g q p := fun h ↦ hpqT h.symm
  have hsecond := htry q p up hqU hpU hupU hpup ⟨uq, huqU, hquq⟩ hpqT'
  rcases hfirst with hroute | hqp
  · exact ⟨p, q, rfl, hroute⟩
  · rcases hsecond with hroute | hpqPocket
    · refine ⟨q, p, ?_, hroute⟩
      ext v
      simp [or_comm]
    · exact (not_opposite_pockets hg hl h6 hn U s p q b hu hs hpU hqU hbU hpq hpb hqb
        hp hq hb hex ⟨hpqPocket, hqp⟩).elim

end
end RailBridge.Paired
