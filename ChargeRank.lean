import ChargeLabels
import PortBits
import FlatCount
import RainbowCharge

/-!
# A rank estimate after deletion from three binary rows

A component label on the interior needs at most one comparison to extend to the root.
At a vertex that has the two colors in each row, parity recovers one output bit.
-/

namespace RailBridge.Paired
open Finset PairRank
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [DecidableEq J] {g : E → Option V × Option V}
    {e : Fin 4 → E} {b : Fin 4 → V} {r : V}
    {x : Fin 3 → E → Bool} {l : V → J} {f : Fin 3 × Bool → V → V}

theorem charge_rank (hg : Quartic g) (he : Ports g e)
    (hb : ∀ j, g (e j) = (none,some (b j)) ∨ g (e j) = (some (b j),none))
    (hx : ∀ i, Parity g (x i)) (hxor : ∀ d, x 2 d = (x 0 d ^^ x 1 d))
    (hsep : Separates g (fun j : Fin 3 × Bool => color (x j.1) j.2)
      (fun (_ : Unit) _ => (1 : ZMod 2)))
    (hmono : ∀ i k c d, (∀ j, x i (e j) = c) → (∀ j, x k (e j) = d) → i = k)
    {s : Option V} (hs : ∀ i c, ∃ d ∈ star g s, x i d = c)
    (hr : s ≠ none → ∃ i c, ∀ d ∈ star g none, x i d = c)
    (hl : Function.Surjective l)
    (hf : ∀ j, Respects (interior g r) l (color (x j.1) j.2) (f j))
    {O : Finset J} (ho : O.Nonempty) (hc : ∀ v, some v ≠ s → l v ∈ O) (v : V) :
    (∑ j, deficit (f j)) ≤ O.card - 1 +
      if s ≠ none ∧ (univ.filter fun k => l (b k) = l v).card ≤ 2 then 1 else 0 := by
  obtain ⟨w,_,hw,hz,hflat⟩ := rainbow_charge hg hx hxor
  have hsum : ∑ v, w v = 0 := by
    simpa using hflat (0,true) (fun _ => 1) (fun _ _ => rfl)
  obtain ⟨D,hD,hd,hext⟩ := port_bits hg he hb hx hf hmono v
  have hcount : D.card ≤
      if s ≠ none ∧ (univ.filter fun k => l (b k) = l v).card ≤ 2 then 1 else 0 := by
    split
    · exact hD
    · rename_i h
      apply le_of_not_gt
      intro hp
      obtain ⟨hc',i,c,hi⟩ := hd (card_pos.mp hp)
      have hnone : s = none := Classical.byContradiction fun hne => h ⟨hne,hc'⟩
      obtain ⟨d,hd,hc''⟩ := hs i (!c)
      rw [hnone,← he.2] at hd
      obtain ⟨k,_,rfl⟩ := mem_image.mp hd
      simp [hi] at hc''
  apply le_trans _ (Nat.add_le_add_left hcount (O.card - 1))
  refine flat_count hl ho (fun i => (hf i).2) ?_
  intro F hF hD' hagree
  choose z hz' hzF using hext F hF hD'
  obtain ⟨u,hu⟩ := ho
  obtain ⟨y,rfl⟩ := hl u
  have hmissing : s ≠ none → w none = 0 ∧
      ∃ j : Fin 3 × Bool, ∀ d ∈ star g none, d ∉ color (x j.1) j.2 := by
    intro hs'
    obtain ⟨i,c,hc'⟩ := hr hs'
    refine ⟨hz none (hr hs'),(i,!c),fun d h => ?_⟩
    simp [color,hc' d h]
  have hconst := charge_constants hsep hsum hz' (fun i => hflat i _ (hz' i))
    (hw s hs) hmissing (a := ∑ i, F i y) (by
      intro t ht
      simp only [hzF]
      exact hagree t y (hc t ht) hu)
  simpa only [hzF] using hconst

#print axioms charge_rank
end
end RailBridge.Paired
