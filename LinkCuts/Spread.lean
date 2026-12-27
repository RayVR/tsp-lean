import LinkCuts.Balance

/-!
# Simultaneous separation of two links at every connected block

Choose two links with ends in the same class at the block.
Balance that pair and refine the orientation into a proper coloring.
The links can appear in the choices at both their ends.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {M : Finset E} {z : V → Bool} {T : I → Finset E}

/-- For any one color, at least two incident edges have other colors. -/
def Spread (g : E → V × V) (k : E → Fin 4) : Prop :=
  ∀ v c, 2 ≤ ((star g v).filter fun e => k e ≠ c).card

omit [Fintype I] [DecidableEq E] in
private theorem pin_class {p : E → V} (hp : ∀ e, e ∈ star g (p e))
    (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    {i : I} {e : E} (h : e ∈ star (Prod.map l l ∘ g) i) :
    z (p e) = z (pin g (block l i) e) ↔ l (p e) = i := by
  have hu := mem_border.mp (star_links g l i ▸ h : e ∈ border g (block l i))
  simp only [mem_block] at hu
  rcases (star_ends.mp (hp e)).2 with hw|hw <;> rw [← hw] <;>
    by_cases hy : l (g e).1 = i <;> by_cases hj : l (g e).2 = i <;>
      simp [pin,hy,hj,hz e,(hz e).symm] at hu ⊢

omit [Fintype I] in
theorem same_class_links (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hj : ∀ i, Joins g univ (block l i)) {a b : I → E}
    (ha : ∀ i, a i ∈ star (Prod.map l l ∘ g) i) (hb : ∀ i, b i ∈ star (Prod.map l l ∘ g) i)
    (hn : ∀ i, a i ≠ b i)
    (hs : ∀ i, z (pin g (block l i) (a i)) = z (pin g (block l i) (b i))) :
    ∃ k, Proper g k ∧ ∀ i, k (a i) ≠ k (b i) := by
  let T i := ({a i,b i} : Finset E)
  have ht (i) : T i ⊆ star (Prod.map l l ∘ g) i :=
    insert_subset (ha i) (singleton_subset_iff.mpr (hb i))
  have hc (i) : (T i).card = 2 := card_pair (hn i)
  obtain ⟨p,hp,hb',hd⟩ := boundary_groups hg.degree (fun e h => hz e (congrArg z h)) hj ht
    (fun i => by rw [hc]; decide)
  obtain ⟨k,hk,hf⟩ := FactorSwap.proper_refinement hg hz (tail_factor hg hz hp hb')
  refine ⟨k,hk,fun i he => ?_⟩
  have hx : z (p (a i)) = z (p (b i)) := by simpa using hf _ _ he
  have hw := pin_class hp hz (ha i)
  rw [hs,hx,pin_class hp hz (hb i)] at hw
  have hs' := hd i
  rw [hc,card_filter,sum_pair (hn i)] at hs'
  by_cases ha' : l (p (a i)) = i <;> simp [hw,ha'] at hs'

private theorem split_colors (a b : Fin 4) (hn : a ≠ b) :
    ∃ j : Fin 3, pattern j.succ a ≠ pattern j.succ b := by
  revert a b
  decide

omit [Fintype I] in
theorem spread_coloring (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hj : ∀ i, Joins g univ (block l i))
    (hn : ∀ i, 3 ≤ (star (Prod.map l l ∘ g) i).card) :
    ∃ k, Proper g k ∧ Spread (Prod.map l l ∘ g) k := by
  have h (i) : ∃ a ∈ star (Prod.map l l ∘ g) i, ∃ b ∈ star (Prod.map l l ∘ g) i, a ≠ b ∧
      z (pin g (block l i) a) = z (pin g (block l i) b) := by
    apply exists_ne_map_eq_of_card_lt_of_maps_to (t := (univ : Finset Bool))
      (f := fun e => z (pin g (block l i) e)) _ (by simp)
    rw [card_univ,Fintype.card_bool]
    exact hn i
  choose a ha b hb hd he using h
  obtain ⟨k,hk,hw⟩ := same_class_links hg hz hj ha hb hd he
  refine ⟨k,hk,fun i c => ?_⟩
  let D := star (Prod.map l l ∘ g) i
  obtain ⟨e,hm,hx⟩ : ∃ e ∈ D, k e ≠ c := by
    by_cases hh : k (a i) = c
    · exact ⟨b i,hb i,hh ▸ (hw i).symm⟩
    exact ⟨a i,ha i,hh⟩
  obtain ⟨j,hj⟩ := split_colors _ _ hx
  let X := color (cut k j) (cut k j e)
  have hy : Even (X ∩ D).card := by
    rw [show D = border g (block l i) from star_links g l i]
    exact even_inter_border (even_color (hk.parity j) hg _) _
  have hp := card_pos.mpr (show (X ∩ D).Nonempty from
    ⟨e,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,hm⟩⟩)
  obtain ⟨m,hm'⟩ := hy
  refine le_trans (b := (X ∩ D).card) (by omega) (card_le_card ?_)
  intro f hf
  obtain ⟨ha,hb⟩ := mem_inter.mp hf
  have hf : pattern j.succ (k f) = pattern j.succ (k e) := (mem_filter.mp ha).2
  exact mem_filter.mpr ⟨hb,fun h => hj (hf.symm.trans (congrArg _ h))⟩

#print axioms same_class_links
#print axioms spread_coloring

end
end RailBridge.SixBlock
