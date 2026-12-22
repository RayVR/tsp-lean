import CycleMidpoint.PairChange
import CycleMidpoint.GlobalSelection

/-!
# A change away from a specified vertex
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Uniform RailBridge.Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A B C : Finset E} {v w : V} {P Q : Finset (Finset E)}

/-- In a simple quartic graph with six or more edges on each nonsingleton cut,
a balanced change avoids the specified root. -/
theorem rooted_change (g : E → V × V) (r : V)
    (hq : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ v w : V, v ≠ w → (star g v ∩ star g w).card ≤ 1)
    (hSix : ∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card → 6 ≤ (border g U).card) :
    HasChange g r := by
  by_contra hn
  have hlong : LongCycles g r := by
    intro A hc hr he
    by_contra! hk
    exact hn (change_of_short_even_circuit hl hSix hc (Nat.even_iff.mpr he) hk
      (disjoint_left.mpr fun _ h₁ h₂ => hr ((vertex_iff hl).mpr
        ⟨_, mem_inter.mpr ⟨h₁, h₂⟩⟩)))
  obtain ⟨P, h⟩ := exists_best g r
  obtain ⟨u, w, huw, hru, hrw⟩ := h.through hq hl r
  have off : ∀ a : ↥P, a ∉ ({u, w} : Finset ↥P) → r ∉ vertices g a.val := by
    intro a ha hr
    rcases h.only_two hq hl u.prop w.prop a.prop (val_ne huw.1) hru hrw hr with e | e
    · exact ha (mem_insert.mpr (.inl (Subtype.ext e)))
    · exact ha (mem_insert.mpr (.inr (mem_singleton.mpr (Subtype.ext e))))
  have hp : Clique (meet g P) {u, w} := by
    intro a ha b hb hne
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hne rfl).elim
    · exact huw
    · exact meet_symm _ _ huw
    · exact (hne rfl).elim
  rcases exists_stable_even_or_pair (meet_symm g P) (meet_irrefl g P)
    (h.meet_connected hq) {u, w} (by simp [huw.1]) hp (h.other hq hl hs huw)
    (fun a ha => h.three_neighbors hq hl hlong a (off a ha))
    (fun a => a.val.card % 2 = 0) with
    ⟨a, hra, he, hsa⟩ | ⟨a, b, hra, hrb, ha, hb, hab, hsa, hsb, hjoint⟩
  · exact hn (change_of_stable_even_cycle h.toMaximum hq hl hSix a hsa
      (off a hra) (Nat.even_iff.mpr he))
  · obtain ⟨v, hv⟩ := hab.2
    obtain ⟨hva, hvb⟩ := mem_inter.mp hv
    have pair : Selected g r a b v :=
      ⟨h, hq, hl, hSix, hlong, hab.1, hva, hvb, by omega, by omega, off a hra,
        off b hrb, hsa, hsb, hjoint⟩
    exact hn (pair.change hs)

#print axioms rooted_change

end CycleMidpoint
