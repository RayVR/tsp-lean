import BoundaryPrices.TerminalCuts

/-!
# A repair on the exterior for one selected split

Deletion of the root can leave four separate components.
Removing the specified ban suffices even if another ban remains.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix symmDiff Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u : V} {S : Finset V}
    {d : Row E} {b : Bool} {A : Finset E} {o : E}
    {X Y : Type} {f : X → Row E} {h : Y → Row E}

omit [DecidableEq E] in
theorem outside_ports (hd : CleanSix g u S d) {e : E} (he : e ∈ border g S) :
    e ∈ border g (Sᶜ.erase u) := by
  obtain ⟨h₁,h₂⟩ := hd.2.2 e he
  simpa only [mem_border,mem_erase,h₁,h₂,ne_eq,not_false_eq_true,true_and,mem_compl,
    not_iff_not] using he

theorem outside_cut (hd : CleanSix g u S d)
    (ha : color d.x b ∩ border g S = A)
    (hr : ∀ j, Local g u Sᶜ (h j) ∧ Same g S (h j) d)
    {j : Y} {k : ↥((A.erase o).powersetCard 2)} (hk : splitAt g u Sᶜ b A o h j k)
    {D : Finset E}
    (hD : ∀ e ∈ inside g (Sᶜ.erase u),
      ¬ Trace g u Sᶜ (((h j).addEdges {e}).edges b) A o k.val → e ∈ D) :
    ∃ B ⊆ Sᶜ.erase u, A ∩ border g B = k.val ∧ across g (Sᶜ.erase u) B ⊆ D := by
  let R := Sᶜ.erase u
  let Z := inside g R \ D
  have hv := (hr j).1.2 b
  rw [active_compl,(hr j).2.active,active_of_clean hd.2.2 hd.2.1,ha] at hv
  have ht : Trace g u Sᶜ (((h j).addEdges Z).edges b) A o k.val := by
    refine trace_all hv hk ?_
    intro e he
    by_contra hn
    exact (mem_sdiff.mp he).2 (hD e (mem_sdiff.mp he).1 hn)
  obtain ⟨hsub,_,w,hw,hport⟩ := ht
  let B := R.filter fun v => w v
  have hb : B ⊆ R := filter_subset _ _
  refine ⟨B,hb,?_,?_⟩
  · ext e
    by_cases he : e ∈ A
    · have hbr : e ∈ border g S := (mem_inter.mp (ha.symm ▸ he)).2
      have hbr' : e ∈ border g Sᶜ := by simpa only [mem_border,mem_compl,not_iff_not] using hbr
      have hp := (port_side hbr' (Subset.refl _)).mpr hbr'
      have hne : port g Sᶜ e ≠ u := by
        unfold port
        split
        · exact (hd.2.2 e hbr).1
        exact (hd.2.2 e hbr).2
      have hp' : port g Sᶜ e ∈ R := mem_erase.mpr ⟨hne,hp⟩
      rw [mem_inter,hport e he,← port_side hbr' (hb.trans (erase_subset _ _))]
      simp only [B,mem_filter,hp',he,true_and]
    exact iff_of_false (fun h => he (mem_inter.mp h).1) (fun h => he (hsub h))
  intro e he
  refine Classical.byContradiction (fun hn => ?_)
  have hZ : e ∈ Z := mem_sdiff.mpr ⟨(mem_inter.mp he).1,hn⟩
  obtain ⟨h₁,h₂,hne⟩ := mem_across.mp he
  have h₁' := (mem_erase.mp h₁).1
  have h₁'' := (mem_erase.mp h₁).2
  have h₂' := (mem_erase.mp h₂).1
  have h₂'' := (mem_erase.mp h₂).2
  have hz := hw e (by rw [Row.more]; exact mem_union_right _ hZ) h₁'' h₂'' h₁' h₂'
  exact hne (by simp only [B,R,mem_filter,h₁,h₂,hz,true_and])

#print axioms outside_cut

end
end RailBridge.ShorePrice
