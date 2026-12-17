import SpliceEven
import SpliceSplits

/-!
# Half-integral inequalities for vertex substitution

Each split has a nonempty part on each side after a choice of
orientation and a complement on the right. For an odd number
of splits, the two depth parities differ. Use the price bound
on the side with even depths.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {x : Option A → Option A → ℝ} {y : Option B → Option B → ℝ}

theorem splice_price (hx : Feasible x) (hy : Feasible y)
    (hn : 3 ≤ Fintype.card (Option A)) (hn' : 3 ≤ Fintype.card (Option B))
    (M : Multiset (Finset (A ⊕ B))) (H : A ⊕ B → ℕ)
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ)
    (he : ∀ u v, Even (lengthSum M u v)) (ho : Odd M.card) :
    (M.card : ℝ)+1 ≤ objective (rounded (halfDist M) H) (splice x y) := by
  rw [Fintype.card_option] at hn hn'
  haveI : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨L,R,hl,hr,hL,hR,ha,hb,hc,hp⟩ := splice_splits M hm
  have heL (a d) : Even (lengthSum L a d) := (ha a d) ▸ he (.inl a) (.inl d)
  have heR (b d) : Even (lengthSum R b d) := (hb b d) ▸ he (.inr b) (.inr d)
  have hlr (a b) : depth L a + depth R b ≤ 2 * halfDist M (.inl a) (.inr b) + M.card := by
    unfold halfDist
    have h := Nat.even_iff.mp (he (.inl a) (.inr b))
    have hh := hc a b
    omega
  have hs (a b) : halfDist M a b = halfDist M b a := by
    unfold halfDist
    rw [length_symm M a b]
  have h1 (a b) : (depth L a + depth R b) % 2 = M.card % 2 := by
    have h := Nat.even_iff.mp (he (.inl a) (.inr b))
    have hh := hp a b
    omega
  let u := Classical.choice (inferInstance : Nonempty A)
  let v := Classical.choice (inferInstance : Nonempty B)
  by_cases h : Even (depth L u)
  · have hq (b) : depth R b % 2 = M.card % 2 := by
      have hh := h1 u b
      rw [Nat.even_iff] at h
      omega
    exact even_left hx hy.1 (by simpa using hn) L R hl hr _ ho hL hR heL heR
      (fun a => Nat.even_iff.mpr (by have := hq v; have := h1 a v; omega)) hq (halfDist M) H
      (fun _ _ => hs _ _) (by simp [halfDist,ha]) (by simp [halfDist,hb]) hlr
  · have hq (b) : Even (depth R b) := by
      have hh := h1 u b
      rw [Nat.even_iff] at h ⊢
      rw [Nat.odd_iff] at ho
      omega
    have hp' (a) : depth L a % 2 = M.card % 2 := by
      have := h1 a v
      have := Nat.even_iff.mp (hq v)
      omega
    rw [splice_swap]
    exact even_left hy hx.1 (by simpa using hn') R L hr hl _ ho hR hL heR heL hq hp'
      (fun a b => halfDist M a.swap b.swap) (fun a => H a.swap)
      (fun _ _ => hs _ _) (by simp [halfDist,hb]) (by simp [halfDist,ha])
      (fun b a => by simp only [Sum.swap_inl,Sum.swap_inr]; rw [hs,add_comm]; exact hlr a b)

#print axioms splice_price
end
end HalfCuts
