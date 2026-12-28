import ThirdCuts.Division
import TightEdges

/-!
# Internal connections on a shore

A row connects the cities of a shore by contacts with both ends on the shore.
Even degree and four uses apply to the full stars of those cities.
-/

namespace RailBridge.ThirdCuts
open Finset CutParityLaw
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → V × V}
    {A B S : Finset V} {m n : E → Mask}

/-- The properties required when a shore is complete. -/
structure Complete (g : E → V × V) (S : Finset V) (m : E → Mask) : Prop where
  four : ∀ v ∈ S, ∀ e ∈ rim g {v}, Four (m e)
  even : ∀ v ∈ S, ∀ r, Even (∑ e ∈ rim g {v}, (m e r).toNat)
  span : ∀ (r : Row) (f : V → Bool),
    (∀ e ∈ body g S, m e r = true → f (g e).1 = f (g e).2) →
    ∀ u ∈ S, ∀ v ∈ S, f u = f v

theorem complete_one {v : V} (hf : ∀ e ∈ rim g {v}, Four (m e))
    (he : ∀ r, Even (∑ e ∈ rim g {v}, (m e r).toNat)) : Complete g {v} m := by
  refine ⟨?_,?_,?_⟩
  · simpa only [mem_singleton,forall_eq] using hf
  · simpa only [mem_singleton,forall_eq] using he
  intro r f _ u hu w hw
  rw [mem_singleton.mp hu,mem_singleton.mp hw]

theorem rim_away (hd : Disjoint A B) {e : E} (he : e ∈ rim g A) : e ∉ body g B := by
  intro hb
  obtain ⟨h₁,h₂⟩ := (mem_body _).mp hb
  apply (mem_rim _).mp he
  exact iff_of_false (disjoint_right.mp hd h₁) (disjoint_right.mp hd h₂)

theorem Complete.preserve (h : Complete g A m) (hd : Disjoint A B)
    (hn : ∀ e ∉ body g B, n e = m e) : Complete g A n := by
  have same (v) (hv : v ∈ A) (e) (he : e ∈ rim g {v}) : n e = m e :=
    hn e (rim_away (disjoint_singleton_left.mpr (disjoint_left.mp hd hv)) he)
  refine ⟨fun v hv e he => ?_,fun v hv r => ?_,fun r f hf => h.span r f ?_⟩
  · rw [same v hv e he]
    exact h.four v hv e he
  · rw [sum_congr rfl (g := fun e => (m e r).toNat)
      (fun e he => congrArg (fun t : Mask => (t r).toNat) (same v hv e he))]
    exact h.even v hv r
  intro e he h₁
  apply hf e he
  rw [hn _ (fun hb => disjoint_left.mp hd ((mem_body _).mp he).1 ((mem_body _).mp hb).1)]
  exact h₁

theorem on_both (hd : Disjoint A B) {e : E} (ha : e ∈ rim g A) (hb : e ∈ rim g B) :
    ((g e).1 ∈ A ∧ (g e).2 ∈ B) ∨ ((g e).1 ∈ B ∧ (g e).2 ∈ A) := by
  have hx := (mem_rim _).mp ha
  have hy := (mem_rim _).mp hb
  have h1 := show (g e).1 ∈ A → (g e).1 ∉ B from fun h => disjoint_left.mp hd h
  have h2 := show (g e).2 ∈ A → (g e).2 ∉ B from fun h => disjoint_left.mp hd h
  tauto

theorem Complete.attach (ha : Complete g A m) (hb : Complete g B m) (hd : Disjoint A B)
    (h : ∀ r, ∃ e, e ∈ rim g A ∧ e ∈ rim g B ∧ m e r = true) :
    Complete g (A ∪ B) m := by
  refine ⟨fun v hv => (mem_union.mp hv).elim (ha.four v) (hb.four v),
    fun v hv => (mem_union.mp hv).elim (ha.even v) (hb.even v),?_⟩
  intro r f hf
  have flat (T : Finset V) (ht : T ⊆ A ∪ B) (hc : Complete g T m) :
      ∀ u ∈ T, ∀ v ∈ T, f u = f v := by
    apply hc.span r
    intro e he
    obtain ⟨h₁,h₂⟩ := (mem_body _).mp he
    exact hf e ((mem_body _).mpr ⟨ht h₁,ht h₂⟩)
  obtain ⟨e,hx,hy,he⟩ := h r
  obtain ⟨u,hu,v,hv,huv⟩ : ∃ u ∈ A, ∃ v ∈ B, f u = f v := by
    rcases on_both hd hx hy with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨_,h₁,_,h₂,hf e ((mem_body _).mpr
        ⟨mem_union_left _ h₁,mem_union_right _ h₂⟩) he⟩
    exact ⟨_,h₂,_,h₁,(hf e ((mem_body _).mpr
      ⟨mem_union_right _ h₁,mem_union_left _ h₂⟩) he).symm⟩
  have eq (w) (hw : w ∈ A ∪ B) : f u = f w := by
    rcases mem_union.mp hw with h₁|h₂
    · exact flat A subset_union_left ha u hu w h₁
    exact huv.trans (flat B subset_union_right hb v hv w h₂)
  exact fun w hw z hz => (eq w hw).symm.trans (eq z hz)

variable [DecidableEq E]

omit [Fintype E] in
private theorem pieces (G H : Finset E) : G \ H ∪ G ∩ H = G := by
  ext e
  simp only [mem_union,mem_sdiff,mem_inter]
  tauto

/-- The three tight boundaries force the three packets to have equal size. -/
theorem triples (hd : Disjoint A B) (ha : (rim g A).card = 6)
    (hb : (rim g B).card = 6) (hs : (rim g (A ∪ B)).card = 6) :
    ∃ X Y Z, Division X Y (rim g (A ∪ B)) ∧ Division X Z (rim g A) ∧
      Division Y Z (rim g B) ∧ Z ⊆ body g (A ∪ B) := by
  let X := rim g A \ rim g B
  let Y := rim g B \ rim g A
  let Z := rim g A ∩ rim g B
  have hx : X ∪ Z = rim g A := pieces _ _
  have hy : Y ∪ Z = rim g B := by unfold Y Z; rw [inter_comm,pieces]
  have hw : X ∪ Y = rim g (A ∪ B) := by
    ext e
    have h₁ (h : (g e).1 ∈ A) : (g e).1 ∉ B := disjoint_left.mp hd h
    have h₂ (h : (g e).2 ∈ A) : (g e).2 ∉ B := disjoint_left.mp hd h
    simp only [X,Y,mem_union,mem_sdiff,mem_rim]
    tauto
  have dx : Disjoint X Z := disjoint_left.mpr fun _ h he =>
    (mem_sdiff.mp h).2 (mem_inter.mp he).2
  have dy : Disjoint Y Z := disjoint_left.mpr fun _ h he =>
    (mem_sdiff.mp h).2 (mem_inter.mp he).1
  have dw : Disjoint X Y := disjoint_left.mpr fun _ h he =>
    (mem_sdiff.mp h).2 (mem_sdiff.mp he).1
  rw [← hx,card_union_of_disjoint dx] at ha
  rw [← hy,card_union_of_disjoint dy] at hb
  rw [← hw,card_union_of_disjoint dw] at hs
  refine ⟨X,Y,Z,⟨by omega,by omega,dw,hw⟩,⟨by omega,by omega,dx,hx⟩,
    ⟨by omega,by omega,dy,hy⟩,?_⟩
  intro e he
  obtain ⟨hu,hv⟩ := mem_inter.mp he
  rcases on_both hd hu hv with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact (mem_body _).mpr ⟨mem_union_left _ h₁,mem_union_right _ h₂⟩
  exact (mem_body _).mpr ⟨mem_union_right _ h₁,mem_union_left _ h₂⟩

end
end RailBridge.ThirdCuts
