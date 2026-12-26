import BoundaryPrices.SixFlags
import SplitRepairs

/-!
# One more repair edge at a clean six-edge cut

The two shores have specified laws of partial rows.
Only edges off the boundary can supply the new repair.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {S : Finset V}
    {d : Row E} {b : Bool} {A : Finset E} {o : E}
    {I J X Y : Type} {f : X → Row E} {h : Y → Row E}

/-- Include a set of new edges in the repair of both colors. -/
def Row.addEdges (r : Row E) (Z : Finset E) : Row E := ⟨r.x,r.H ∪ Z⟩

variable {e : E} {z : Row E} {Z : Finset E}

omit [Fintype V] in
theorem Same.addEdges (hs : Same g S z d) (he : ∀ e ∈ Z, e ∉ border g S) :
    Same g S (z.addEdges Z) d := by
  intro a ha
  simpa [Row.addEdges,show a ∉ Z from fun h => he a h ha] using hs a ha

omit [Fintype V] in
theorem Local.addEdges (hz : Local g u S z) (Z : Finset E) : Local g u S (z.addEdges Z) := by
  refine ⟨hz.1,fun t w hw h => ?_⟩
  have hsub : z.edges t ⊆ (z.addEdges Z).edges t :=
    union_subset_union Subset.rfl subset_union_left
  exact hz.2 t w (fun _ ha => hw _ (hsub ha)) fun a ha => by
    obtain ⟨⟨ha,hb⟩,hc⟩ := mem_active.mp ha
    exact h _ (mem_active.mpr ⟨⟨hsub ha,hb⟩,hc⟩)

omit [Fintype V] in
theorem glue_addEdges {r s : Row E} :
    glue g S (r.addEdges Z) (s.addEdges Z) = (glue g S r s).addEdges Z := by
  simp only [glue,Row.addEdges,Row.mk.injEq,true_and]
  ext k
  simp only [mem_union,mem_inter,mem_sdiff]
  tauto

theorem six_add_iff (hu : u ∉ S) (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    (hz : ∀ e ∈ Z, e ∉ border g S) (i : X) (j : Y) :
    Valid g u ((glue g S (f i) (h j)).addEdges Z) ↔
      Join.Compatible (splitAt g u S b A o (fun i => (f i).addEdges Z))
        (splitAt g u Sᶜ b A o (fun j => (h j).addEdges Z)) i j := by
  rw [← glue_addEdges]
  exact six_split_iff (f := fun i => (f i).addEdges Z) (h := fun j => (h j).addEdges Z)
    hu hd ha h4 ho (fun i => ⟨(hl i).1.addEdges Z,(hl i).2.addEdges hz⟩)
    (fun j => ⟨(hr j).1.addEdges Z,(hr j).2.addEdges hz⟩) i j

omit [Fintype V] in
theorem trace_sub {T : Finset E}
    (hz : Trace g u S ((z.addEdges Z).edges b) A o T) :
    Trace g u S (z.edges b) A o T := by
  obtain ⟨h,h',w,hw,hp⟩ := hz
  refine ⟨h,h',w,fun k hk => hw k ?_,hp⟩
  exact (union_subset_union Subset.rfl subset_union_left :
    z.edges b ⊆ (z.addEdges Z).edges b) hk

omit [Fintype V] in
private theorem trace_keep {T : Finset E} (he : e ∉ inside g S)
    (hz : Trace g u S (z.edges b) A o T) :
    Trace g u S ((z.addEdges {e}).edges b) A o T := by
  obtain ⟨h,h',w,hw,hp⟩ := hz
  refine ⟨h,h',w,?_,hp⟩
  intro k hk ha hb
  have hne : k ≠ e := fun h => he (h ▸ mem_inside.mpr ⟨ha,hb⟩)
  exact hw k (by simpa [Row.addEdges,Row.edges,hne,or_assoc] using hk) ha hb

/-- The selected edge must clear each split on this shore. -/
def clears (g : E → V × V) (u : V) (S : Finset V) (b : Bool) (A : Finset E)
    (o : E) (z : Row E) (e : E) : Prop :=
  ∀ k : ↥((A.erase o).powersetCard 2),
    ¬ Trace g u S ((z.addEdges {e}).edges b) A o k.val

/-- An edge on the opposite shore has no local condition. -/
def permits (g : E → V × V) (u : V) (S : Finset V) (b : Bool) (A : Finset E)
    (o : E) (z : X → Row E) (P : Finset E) (i : X) (e : E) : Prop :=
  e ∈ P ∧ (e ∈ inside g S → clears g u S b A o (z i) e)

variable {P : Finset E}

omit [DecidableEq E] in
private theorem inside_other (he : e ∉ border g S) (hi : e ∉ inside g S) :
    e ∈ inside g Sᶜ := by
  have hh : (g e).1 ∈ S ↔ (g e).2 ∈ S := not_not.mp fun hn => he (mem_border.mpr hn)
  exact mem_inside.mpr ⟨mem_compl.mpr (fun h => hi (mem_inside.mpr ⟨h,hh.mp h⟩)),
    mem_compl.mpr (fun h => hi (mem_inside.mpr ⟨hh.mpr h,h⟩))⟩

/-- Clearing one side remedies the conflict, even if the other side bans all splits. -/
theorem repair_of_permits (hu : u ∉ S) (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    (hP : ∀ e ∈ P, e ∉ border g S) (i : X) (j : Y)
    (hi : permits g u S b A o f P i e) (hj : permits g u Sᶜ b A o h P j e) :
    Valid g u ((glue g S (f i) (h j)).addEdges {e}) := by
  have he := hP e hi.1
  apply (six_add_iff hu hd ha h4 ho hl hr (Z := {e}) (by simpa using he) i j).mpr
  intro k h1 h2
  by_cases hmem : e ∈ inside g S
  · exact hi.2 hmem k h1
  exact hj.2 (inside_other he hmem) k h2

#print axioms repair_of_permits

variable {p : X → ℝ} {q : Y → ℝ} {cap : E → ℝ}

omit [DecidableEq E] in
private theorem inside_disjoint (hi : e ∈ inside g S) (hj : e ∈ inside g Sᶜ) : False :=
  mem_compl.mp (mem_inside.mp hj).1 (mem_inside.mp hi).1

/-- On a conflicting pair, the local test is also necessary if the edge is on
the left or the right action allows some split. -/
theorem permits_of_repair (hu : u ∉ S) (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    (hP : ∀ e ∈ P, e ∉ border g S) (i : X) (j : Y)
    (he : e ∈ P) (hc : e ∈ inside g S ∨ ¬ ∀ k, splitAt g u Sᶜ b A o h j k)
    (hn : ¬ Valid g u (glue g S (f i) (h j)))
    (hv : Valid g u ((glue g S (f i) (h j)).addEdges {e})) :
    permits g u S b A o f P i e ∧ permits g u Sᶜ b A o h P j e := by
  have h0 := mt (six_split_iff hu hd ha h4 ho hl hr i j).mpr hn
  unfold Join.Compatible at h0
  push_neg at h0
  obtain ⟨k,hk,hk'⟩ := h0
  have hh := hP e he
  have h1 := (six_add_iff hu hd ha h4 ho hl hr (Z := {e}) (by simpa using hh) i j).mp hv
  refine ⟨⟨he,?_⟩,⟨he,?_⟩⟩
  · intro hi t ht
    obtain rfl := split_unique hu ha h4 ho hl i k t hk (trace_sub ht)
    exact h1 k ht (trace_keep (inside_disjoint hi) hk')
  intro hj t ht
  have hi : e ∉ inside g S := fun h => inside_disjoint h hj
  by_cases heq : k = t
  · subst t
    exact h1 k (trace_keep hi hk) ht
  exact (hc.resolve_left hi) (split_all h4 ho j k t hk' (trace_sub ht) heq)

#print axioms permits_of_repair

variable [Fintype X] [Fintype Y]

/-- Four families of capacity inequalities suffice for one more edge.
The test is exact for repairs on the left. It is also exact on both shores
when each exterior action permits some split. -/
theorem six_capacity (hu : u ∉ S) (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    (hP : ∀ e ∈ P, e ∉ border g S)
    (hB : ∀ e ∈ P, ∀ j, e ∈ inside g S ∨ ¬ ∀ k, splitAt g u Sᶜ b A o h j k)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (he : ∑ i, p i = ∑ j, q j)
    (hc : ∀ e, 0 ≤ cap e) :
    Routed p q (fun i j => Valid g u (glue g S (f i) (h j)))
      (fun i j e => e ∈ P ∧ Valid g u ((glue g S (f i) (h j)).addEdges {e})) cap ↔
    ∀ k (D F : Finset E),
      (∑ i ∈ confined (splitTest (splitAt g u S b A o f) k) (permits g u S b A o f P) D, p i) +
      (∑ j ∈ confined (banTest (splitAt g u Sᶜ b A o h) k) (permits g u Sᶜ b A o h P) F, q j) ≤
        (∑ j, q j) + ∑ e ∈ D ∩ F, cap e := by
  refine Iff.trans ?_ (route_iff_splits (A := permits g u S b A o f P)
    (B := permits g u Sᶜ b A o h P) hp hq he hc (split_unique hu ha h4 ho hl)
    (split_all h4 ho) (six_split_iff hu hd ha h4 ho hl hr))
  constructor
  · intro hR
    apply hR.change
    intro i j e hh
    exact or_iff_not_imp_left.mpr fun hn =>
      permits_of_repair hu hd ha h4 ho hl hr hP i j hh.1 (hB e hh.1 j) hn hh.2
  intro hR
  exact hR.change fun i j e hh =>
    Or.inr ⟨hh.1.1,repair_of_permits hu hd ha h4 ho hl hr hP i j hh.1 hh.2⟩

#print axioms six_capacity

end
end RailBridge.ShorePrice
