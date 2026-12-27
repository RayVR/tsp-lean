import LinkCuts.Shares

/-!
# A cut test with three prices

An end in the shore has price six, four or three. Its price depends
on the number of other edges that stay in the shore.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

/-- In units of one forty-eighth. -/
def share (n : ℕ) : ℕ := if n = 0 then 6 else if n = 1 then 4 else 3

theorem share_anti : Antitone share := by
  intro a b h
  unfold share
  split_ifs <;> omega

/-- Each end pays according to its internal degree. The cut needs one
unit in total after exclusion of the protected edges. -/
def LinkCuts (g : E → V × V) (Z : Finset E) : Prop :=
  ∀ A : Finset V, A.Nonempty → A.card ≤ Aᶜ.card →
    48 ≤ ∑ e ∈ border g A \ Z, share (star g (pin g A e) \ border g A).card

/-- Each row gets the price for the degree in that row. -/
def rowShare (g : E → V × V) (X : Finset E) (v : V) : ℕ :=
  share (star g v ∩ X).card

theorem LinkCuts.covers (h : LinkCuts g Z) (X : Finset E) :
    CoversCuts g X Z (fun v _ => rowShare g X v) 48 := by
  intro A ha hc hd
  apply (h A ha hc).trans
  refine sum_le_sum fun e _ => share_anti (card_le_card ?_)
  intro a ha
  obtain ⟨hs,hx⟩ := mem_inter.mp ha
  exact mem_sdiff.mpr ⟨hs,disjoint_left.mp hd hx⟩

theorem LinkCuts.eight (h : LinkCuts g Z) {A : Finset V} (ha : A.Nonempty)
    (hc : A.card ≤ Aᶜ.card) : 8 ≤ (border g A \ Z).card := by
  have hu := (h A ha hc).trans (sum_le_sum (g := fun _ => 6) (fun _ _ => share_anti (Nat.zero_le _)))
  rw [sum_const,smul_eq_mul] at hu
  omega

/-- A direct sufficient test. The first two amounts apply to one and
two vertices. At order two, one internal edge suffices for this test. -/
theorem link_cuts_of_sizes
    (hc : ∀ A : Finset V, A.Nonempty → A.card ≤ Aᶜ.card →
      min 16 (4 * A.card + 4) ≤ (border g A \ Z).card)
    (hp : ∀ A : Finset V, A.card = 2 → A.card ≤ Aᶜ.card →
      (border g A \ Z).card < 16 → ∀ v ∈ A, (star g v \ border g A).card ≤ 1) :
    LinkCuts g Z := by
  intro A ha hd
  have hh := hc A ha hd
  have hn := card_pos.mpr ha
  let r := if A.card = 1 then 6 else if (border g A \ Z).card < 16 then 4 else 3
  have hu : 48 ≤ ∑ _e ∈ border g A \ Z, r := by
    rw [sum_const,smul_eq_mul]
    unfold r
    split_ifs <;> omega
  refine hu.trans (sum_le_sum fun e he => ?_)
  have hm := pin_mem (mem_sdiff.mp he).1
  generalize hv : pin g A e = v at *
  unfold r
  split
  · next h =>
      obtain ⟨u,rfl⟩ := card_eq_one.mp h
      rw [mem_singleton] at hm
      subst u
      rw [show star g v = border g {v} by ext; simp [Paired.star,border],sdiff_self]
      exact le_rfl
  next h =>
    split
    · next hw => exact share_anti (hp A (by omega) hd hw v hm)
    unfold share
    split_ifs <;> decide

#print axioms LinkCuts.covers
#print axioms link_cuts_of_sizes

end
end RailBridge.SixBlock
