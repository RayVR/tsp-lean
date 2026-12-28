import BoundaryPrices.Atom
import BoundaryPrices.Assistance

/-!
# Exterior edges after deletion of the root

For each partition of the exterior, add the root to each part.
Each new cut has at least six edges. The original shore and the root
account for at most ten exits. An edge between the two parts accounts for two.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {S : Finset V}
    {d : Row E} {b : Bool} {A : Finset E} {o : E}
    {X Y : Type} {f : X → Row E} {h : Y → Row E}

private theorem root_count (hu : u ∉ S) (W : Finset V) (hw : W ⊆ Sᶜ.erase u) :
    (border g (W ∪ S)).card + (border g (insert u W)).card ≤
    (border g S).card + (border g {u}).card + 2 * (across g (Sᶜ.erase u) W).card := by
  have hc (B : Finset E) : B.card = ∑ e : E, if e ∈ B then 1 else 0 := by simp
  simp only [hc,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have hus : u ∉ W := fun h => (mem_erase.mp (hw h)).1 rfl
  have loc (v : V) :
      (v ∈ W ∧ v ∉ S ∧ v ≠ u) ∨ (v ∉ W ∧ v ∈ S ∧ v ≠ u) ∨
      (v ∉ W ∧ v ∉ S ∧ v = u) ∨ (v ∉ W ∧ v ∉ S ∧ v ≠ u) := by
    by_cases h : v ∈ W
    · exact .inl ⟨h,mem_compl.mp (mem_erase.mp (hw h)).2,(mem_erase.mp (hw h)).1⟩
    by_cases h' : v ∈ S
    · exact .inr (.inl ⟨h,h',fun t => hu (t ▸ h')⟩)
    exact .inr (.inr (if h'' : v = u then .inl ⟨h,h',h''⟩ else .inr ⟨h,h',h''⟩))
  simp only [mem_border,mem_union,mem_insert,mem_singleton,mem_across,mem_erase,mem_compl]
  rcases loc (g e).1 with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;>
    rcases loc (g e).2 with ⟨d,f,h⟩|⟨d,f,h⟩|⟨d,f,h⟩|⟨d,f,h⟩ <;>
    simp [a,b,c,d,f,h,hu,hus]

/-- The exterior stays connected even with repeated port vertices. -/
theorem outside_connected (hg : Quartic g) (hc : SixCuts g)
    (hu : u ∉ S) (h6 : (border g S).card = 6)
    (W : Finset V) (hw : W ⊆ Sᶜ.erase u) (hn : W.Nonempty)
    (hy : (Sᶜ.erase u \ W).Nonempty) :
    1 ≤ (across g (Sᶜ.erase u) W).card := by
  have hs : S.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at h6
    have hz : border g ∅ = ∅ := by ext; simp
    simp [hz] at h6
  obtain ⟨s,hS⟩ := hs
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy⟩ := hy
  obtain ⟨hy₁,hy₂⟩ := mem_sdiff.mp hy
  obtain ⟨hyu,hyS⟩ := mem_erase.mp hy₁
  obtain ⟨hxu,_⟩ := mem_erase.mp (hw hx)
  have hus : u ∉ W := fun h => (mem_erase.mp (hw h)).1 rfl
  have hsw : s ∉ W := fun h => mem_compl.mp (mem_erase.mp (hw h)).2 hS
  have hsu : s ≠ u := fun h => hu (h ▸ hS)
  have hxs : x ≠ s := fun h => hsw (h ▸ hx)
  have hys : y ≠ s := fun h => mem_compl.mp hyS (h.symm ▸ hS)
  have large (T : Finset V) {a b c d : V} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
      (he : c ∉ T) (hf : d ∉ T) (hef : c ≠ d) : 6 ≤ (border g T).card := by
    rw [card_border_eq_boundary]
    exact hc T (one_lt_card.mpr ⟨a,ha,b,hb,hab⟩)
      (one_lt_card.mpr ⟨c,mem_compl.mpr he,d,mem_compl.mpr hf,hef⟩)
  have h1 := large (W ∪ S) (mem_union_left _ hx) (mem_union_right _ hS)
    hxs (by simp [hy₂,mem_compl.mp hyS]) (by simp [hus,hu]) hyu
  have h2 := large (insert u W) (mem_insert_of_mem hx) (mem_insert_self _ _) hxu
    (by simp [hyu,hy₂]) (by simp [hsu,hsw]) hys
  have hstar : border g {u} = star g u := by ext; simp [Paired.star,ne_eq]
  have h := root_count (g := g) hu W hw
  rw [hstar,hg.degree u] at h
  omega

#print axioms outside_connected

end
end RailBridge.ShorePrice
