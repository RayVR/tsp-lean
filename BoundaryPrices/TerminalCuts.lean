import BoundaryPrices.Interior
import TerminalCuts

/-!
# The three terminal cuts at a clean boundary of size six

Two different splits give three cuts. The sum of their capacities is
twice the capacity of their union.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {S : Finset V}
    {d : Row E} {b : Bool} {A : Finset E} {o : E}
    {X Y : Type} {f : X → Row E} {h : Y → Row E}

variable {D : Finset E} {cap : E → ℝ}

/-- The available edges of a visible row include a full terminal cut
for its split. No edge of that cut occurs in the initial repair. -/
theorem split_cut (hu : u ∉ S) (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A) (h4 : A.card = 4) (ho : o ∈ A)
    (hl : ∀ i, Local g u S (f i) ∧ Same g S (f i) d)
    {i : X} {k : ↥((A.erase o).powersetCard 2)} (hk : splitAt g u S b A o f i k)
    (hD : ∀ e, permits g u S b A o f (inside g S) i e → e ∈ D) :
    ∃ B ⊆ S, A ∩ border g B = k.val ∧ across g S B ⊆ D ∧
      Disjoint (across g S B) (f i).H := by
  let Z := inside g S \ D
  have hv := (hl i).1.2 b
  rw [(hl i).2.active,active_of_clean hd.2.2 hd.2.1,ha] at hv
  have ht : Trace g u S (((f i).addEdges Z).edges b) A o k.val := by
    refine trace_all hv hk ?_
    intro e he
    obtain ⟨hi,hn⟩ := mem_sdiff.mp he
    by_contra h
    apply hn
    refine hD e ⟨hi,fun _ t ht' => ?_⟩
    have heq := split_unique hu ha h4 ho hl i k t hk (trace_sub ht')
    subst t
    exact h ht'
  obtain ⟨hsub,_,w,hw,hport⟩ := ht
  let B := S.filter fun v => w v
  have hb : B ⊆ S := filter_subset _ _
  have hn (e) (he : e ∈ across g S B) : e ∉ ((f i).addEdges Z).edges b := by
    obtain ⟨h₁,h₂,hne⟩ := mem_across.mp he
    intro hm
    have hz := hw e hm h₁ h₂ (fun h => hu (h ▸ h₁)) (fun h => hu (h ▸ h₂))
    exact hne (by simp [B,h₁,h₂,hz])
  refine ⟨B,hb,?_,?_,?_⟩
  · ext e
    by_cases he : e ∈ A
    · have hbr : e ∈ border g S := (mem_inter.mp (ha.symm ▸ he)).2
      have hp := (port_side hbr (Subset.refl S)).mpr hbr
      rw [mem_inter,hport e he,← port_side hbr hb]
      simp [B,hp,he]
    exact iff_of_false (fun h => he (mem_inter.mp h).1) (fun h => he (hsub h))
  · intro e he
    by_contra ht'
    apply hn e he
    rw [Row.more]
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp he).1,ht'⟩)
  · refine disjoint_left.mpr fun e he hh => hn e he ?_
    rw [Row.more]
    exact mem_union_left _ (mem_union_right _ hh)

#print axioms split_cut

omit [Fintype V] in
private theorem three_cuts {B C : Finset V} (hc : ∀ e, 0 ≤ cap e)
    (hB : across g S B ⊆ D) (hC : across g S C ⊆ D) :
    (∑ e ∈ across g S B, cap e) + (∑ e ∈ across g S C, cap e) +
      (∑ e ∈ across g S (B ∆ C), cap e) ≤ 2 * ∑ e ∈ D, cap e := by
  have heq : across g S (B ∆ C) = across g S B ∆ across g S C := by
    simp only [across,cut_xor]
    ext e
    simp only [mem_inter,mem_symmDiff]
    tauto
  let P := across g S B
  let Q := across g S C
  have h := sum_le_sum_of_subset_of_nonneg (union_subset hB hC) (fun e _ _ => hc e)
  have hs : P ∩ Q ⊆ P ∪ Q := inter_subset_left.trans subset_union_left
  rw [heq,symmDiff_eq_sup_sdiff_inf,sup_eq_union,inf_eq_inter]
  linarith only [h,sum_sdiff (f := cap) hs,sum_union_inter (s₁ := P) (s₂ := Q) (f := cap)]

omit [Fintype V] in
/-- Three lower bounds on terminal cuts pay for a conflict with two
different splits. They can have different capacities. -/
theorem two_splits {B C : Finset V} (h4 : A.card = 4) (ho : o ∈ A)
    {k t : ↥((A.erase o).powersetCard 2)} (hne : k ≠ t)
    (hb : B ⊆ S) (hc : C ⊆ S) (hk : A ∩ border g B = k.val) (ht : A ∩ border g C = t.val)
    (hB : across g S B ⊆ D) (hC : across g S C ⊆ D)
    (hcap : ∀ e, 0 ≤ cap e) {r : ↥((A.erase o).powersetCard 2) → ℝ}
    (hcut : ∀ W ⊆ S, ∀ j : ↥((A.erase o).powersetCard 2), A ∩ border g W = j.val →
      r j ≤ ∑ e ∈ across g S W, cap e) :
    (∑ j, r j) ≤ 2 * ∑ e ∈ D, cap e := by
  have hd : (A.erase o).card = 3 := by rw [card_erase_of_mem ho,h4]
  obtain ⟨hk',hk''⟩ := mem_powersetCard.mp k.property
  obtain ⟨ht',ht''⟩ := mem_powersetCard.mp t.property
  obtain ⟨hs,h1,h2⟩ := third_pair hd hk' ht' hk'' ht'' (fun h => hne (Subtype.ext h))
  have hsub : k.val ∆ t.val ⊆ A.erase o := by
    intro e he
    rcases mem_symmDiff.mp he with h|h
    · exact hk' h.1
    exact ht' h.1
  let j : ↥((A.erase o).powersetCard 2) := ⟨_,mem_powersetCard.mpr ⟨hsub,hs⟩⟩
  have hj : j ≠ k := fun h => h1 (congrArg Subtype.val h)
  have hj' : j ≠ t := fun h => h2 (congrArg Subtype.val h)
  have heq : ({k,t,j} : Finset ↥((A.erase o).powersetCard 2)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,three_splits h4 ho]
    simp [hne,hj.symm,hj'.symm]
  have hm : B ∆ C ⊆ S := by
    intro v hv
    rcases mem_symmDiff.mp hv with h|h
    · exact hb h.1
    exact hc h.1
  have hv : A ∩ border g (B ∆ C) = j.val := by
    change _ = k.val ∆ t.val
    rw [← hk,← ht,cut_xor]
    ext e
    simp only [mem_inter,mem_symmDiff]
    tauto
  rw [← heq,sum_insert (by simp [hne,hj.symm]),sum_insert (by simp [hj'.symm]),
    sum_singleton,← add_assoc]
  exact (add_le_add (add_le_add (hcut B hb k hk) (hcut C hc t ht)) (hcut _ hm j hv)).trans
    (three_cuts hcap hB hC)

#print axioms two_splits

end
end RailBridge.ShorePrice
