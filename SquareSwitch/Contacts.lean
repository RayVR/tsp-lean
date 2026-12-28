import SquareSwitch.Connect

/-!
# Partitions of a mixed row

Each square that crosses a partition has two opposite exits.
One of the two edges suffices to represent this square.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

namespace Switches
variable {s : Switches g I} {A B : Finset I} {i : I} {e : E}

def contacts (s : Switches g I) (f : V → V) := (changes g f).image s.idx

theorem rep (s : Switches g I) (hq : ∀ i, s.Square i) (A : Finset I) :
    ∃ j : I → E, (∀ i, s.idx (j i) = i) ∧
      ∀ i, j i ∈ s.active (A ∆ {i}) i := by
  have h (i) : (s.active (A ∆ {i}) i).Nonempty := by
    rw [← card_pos,s.active_two _ _ (hq i)]
    decide
  choose j hj using h
  exact ⟨j,fun i => (mem_filter.mp (mem_inter.mp (hj i)).1).2,hj⟩

variable [Fintype V] {f : V → V}

theorem contacts_exit (hg : Quartic g) (hq : ∀ i, s.Square i)
    (hf : ∀ z ∈ s.row A, f (g z).1 = f (g z).2) (hi : i ∈ s.contacts f) :
    changes g f ∩ s.tile i = s.active (A ∆ {i}) i := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  exact s.exits hg (hq _) hf ⟨e,mem_inter.mpr ⟨he,by simp [tile]⟩⟩

/-- Count the switches that a connected row must use across a partition. -/
theorem required (hg : Quartic g) (hq : ∀ i, s.Square i)
    (hf : ∀ z ∈ s.row A, f (g z).1 = f (g z).2)
    (hb : Connected g (s.row B)) :
    (univ.image f).card - 1 ≤ (s.contacts f ∩ (A ∆ B)).card := by
  obtain ⟨j,hj,hj'⟩ := s.rep hq A
  let S := (changes g f)ᶜ
  let T := (s.contacts f ∩ (A ∆ B)).image j
  have hc : Connected g (S ∪ T) := by
    intro l hl
    apply hb l
    intro e he
    by_contra hn
    have hs : e ∉ S := fun h => hn (hl e (mem_union_left _ h))
    have hy : e ∈ changes g f := by simpa [S] using hs
    have hA (z) (hz : z ∈ s.row A) : l (g z).1 = l (g z).2 :=
      hl z (mem_union_left _ (by simp [S,changes,hf z hz]))
    have ht : s.idx e ∈ s.contacts f ∩ (A ∆ B) :=
      mem_inter.mpr ⟨mem_image_of_mem _ hy,row_change he (fun h => hn (hA e h))⟩
    exact s.across hg (hq (s.idx e)) hA (show e ∈ s.tile (s.idx e) by simp [tile])
      hn _ (hj' _) (hl _ (mem_union_right _ (mem_image_of_mem _ ht)))
  exact (connected_rank hc f (fun z hz => by simpa [S,changes] using hz)).trans card_image_le

theorem contact_count (hg : Quartic g) (hq : ∀ i, s.Square i)
    (hf : ∀ z ∈ s.row A, f (g z).1 = f (g z).2) :
    (changes g f).card = 2 * (s.contacts f).card := by
  rw [card_eq_sum_card_fiberwise (s := changes g f) (t := s.contacts f)
    (f := s.idx) (fun e he => mem_image_of_mem _ he)]
  have h (i) (hi : i ∈ s.contacts f) : ((changes g f).filter fun z => s.idx z = i).card = 2 := by
    rw [show (changes g f).filter (fun z => s.idx z = i) = changes g f ∩ s.tile i by
      ext; simp [tile],contacts_exit hg hq hf hi,s.active_two _ _ (hq i)]
  rw [sum_congr rfl h,sum_const,smul_eq_mul,mul_comm]

end Switches

end
end RailBridge.SquareSwitch
