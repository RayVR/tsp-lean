import RankSplice
import PairFold

/-!
# Two pieces with three common vertices

The two colors have odd degree at the same two ports in each piece.
The third port can have degree zero or two in one color.
-/

namespace RailBridge.Seam
open Finset Paired

variable {L R V E D I : Type}

/-- The two edge sets keep their own indices in the union. -/
def joined (l : L → V) (r : R → V) (a : E → L × L) (b : D → R × R) :
    E ⊕ D → V × V :=
  Sum.elim (Prod.map l l ∘ a) (Prod.map r r ∘ b)

/-- A parity identity on one piece. Only the two ports other than `m` have odd degree. -/
def OddPair (a : E → L × L) (u : Fin 3 → L) (m : Fin 3) (T : Finset E) : Prop :=
  ∀ f : L → ZMod 2, (∑ e ∈ T, (f (a e).1 + f (a e).2)) =
    ∑ j ∈ univ.erase m, f (u j)

/-- The specified color connects all three ports. -/
def Together (a : E → L × L) (u : Fin 3 → L) (T : Finset E) : Prop :=
  ∀ z : L → Bool, (∀ e ∈ T, z (a e).1 = z (a e).2) → ∀ i j, z (u i) = z (u j)

/-- The local rank test uses free connections between all ports. -/
def PortRank [Fintype L] [Fintype E] [Fintype I] (a : E → L × L)
    (u : Fin 3 → L) (p : I → ℝ) (X : I → E → Bool) : Prop :=
  RankBound (Sum.elim a (Prod.map u u))
    (fun i : I × Bool => (color (X i.1) i.2).disjSum univ)
    (fun i => p i.1) (1/3)

end RailBridge.Seam

/-!
# Parity results for three ports

The two odd ports have the same value when a map is equal on each edge.
Two pieces with the same odd ports give an even state in the union.
-/

namespace RailBridge.Seam
open Finset Paired

variable {L R V E D : Type} [Fintype E] [Fintype D]

omit [Fintype E] in
/-- The two ports other than `m` have the same value when `z` is equal on each edge in `T`. -/
theorem OddPair.links {a : E → L × L} {u : Fin 3 → L} {m : Fin 3} {T : Finset E}
    (h : OddPair a u m T) (z : L → Bool) (hz : ∀ e ∈ T, z (a e).1 = z (a e).2)
    (i j : Fin 3) (hi : i ≠ m) (hj : j ≠ m) : z (u i) = z (u j) := by
  by_cases hij : i = j
  · exact congrArg (fun k => z (u k)) hij
  · let f : L → ZMod 2 := fun x => if z x then 1 else 0
    have hsum : (∑ k ∈ univ.erase m, f (u k)) = 0 := by
      rw [← h f]
      exact sum_eq_zero fun e he => by
        simp only [f, hz e he]
        exact CharTwo.add_self_eq_zero _
    have hs : ({i, j} : Finset (Fin 3)) = univ.erase m :=
      eq_of_subset_of_card_le (by simp [insert_subset_iff, hi, hj])
        (by simp [card_pair hij])
    rw [← hs, sum_pair hij] at hsum
    cases hzi : z (u i) <;> cases hzj : z (u j) <;> simp_all [f]

/-- Two pieces with odd degree at the same two ports give an even state in the union. -/
theorem join_even (l : L → V) (r : R → V) {a : E → L × L} {b : D → R × R}
    {u : Fin 3 → L} {v : Fin 3 → R} (hport : ∀ j, l (u j) = r (v j))
    {m : Fin 3} {x : E → Bool} {y : D → Bool} {c : Bool}
    (ha : OddPair a u m (color x c)) (hb : OddPair b v m (color y c)) :
    EvenState (joined l r a b) (color (Sum.elim x y) c) := by
  intro f
  rw [color, sum_filter, Fintype.sum_sum_type]
  simp only [joined, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Prod.map_fst, Prod.map_snd,
    ← sum_filter]
  rw [color] at ha hb
  rw [ha (fun w => f (l w)), hb (fun w => f (r w))]
  simp only [hport]
  exact CharTwo.add_self_eq_zero _

#print axioms OddPair.links
#print axioms join_even

end RailBridge.Seam

namespace RailBridge.Seam
open Finset Paired

variable {L E I W : Type} [Fintype L] [Fintype E] [Fintype I] [Fintype W]

/-- A joint distribution can use a different index set for each piece. -/
theorem PortRank.pull {a : E → L × L} {u : Fin 3 → L} {X : I → E → Bool} {p : I → ℝ}
    (ha : PortRank a u p X) {q : W → ℝ} (hq : ∀ w, 0 ≤ q w) (s : W → I)
    (h : ∀ c : I → ℝ, (∑ w, q w * c (s w)) = ∑ i, p i * c i) :
    PortRank a u q (X ∘ s) := by
  unfold PortRank at ha
  intro α _ l f hc hf
  refine ha.reindex (by norm_num) (q := fun i : W × Bool => q i.1)
    (fun i => hq i.1) (fun i => (s i.1, i.2)) ?_ l f hc hf
  intro c
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  exact h (fun i => ∑ b, c (i,b))

#print axioms PortRank.pull

end RailBridge.Seam
