import ThirdCuts.Joint
import ThirdCuts.Shore
import TreeBalance

/-!
# Arbitrary depth on a tree of cuts of size six

At each node first choose the divisions that the children require.
Assign three new masks at the node and continue into each child.
The second child leaves all incident edges of the first child unchanged.
-/

namespace RailBridge.ThirdCuts
open Finset CutParityLaw
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → V × V}
    {A B S : Finset V} {m n : E → Mask}

variable [DecidableEq E]

/-- One division of the boundary accepts all twelve patterns. -/
def Accepts (g : E → V × V) (S : Finset V) : Prop :=
  ∃ X Y, Division X Y (rim g S) ∧ ∀ m : E → Mask, Ready m X Y →
    ∃ n : E → Mask, (∀ e ∉ body g S, n e = m e) ∧ Complete g S n

theorem Accepts.card (h : Accepts g S) : (rim g S).card = 6 := by
  obtain ⟨X,Y,t,_⟩ := h
  rw [← t.cover,card_union_of_disjoint t.separate,t.left,t.right]

theorem Accepts.one {v : V} (h : (rim g {v}).card = 6) : Accepts g {v} := by
  obtain ⟨X,Y,t⟩ := divide h
  exact ⟨X,Y,t,fun m hm => ⟨m,fun _ _ => rfl,
    complete_one (fun _ he => hm.four t he) (hm.even t)⟩⟩

theorem Accepts.split (ha : Accepts g A) (hb : Accepts g B) (hd : Disjoint A B)
    (hs : (rim g (A ∪ B)).card = 6) : Accepts g (A ∪ B) := by
  obtain ⟨X,Y,Z,hw,hx,hy,hz⟩ := triples hd ha.card hb.card hs
  obtain ⟨L,R,hl,extendA⟩ := ha
  obtain ⟨P,Q,hr,extendB⟩ := hb
  refine ⟨X,Y,hw,fun m hm => ?_⟩
  obtain ⟨f,he,hc,hu,hv⟩ := joint hm hw.left hw.right hx.right hx.separate hy.separate
    (hx.cover.symm ▸ hl : Division L R (X ∪ Z)) (hy.cover.symm ▸ hr : Division P Q (Y ∪ Z))
  obtain ⟨a,hea,hca⟩ := extendA f hu
  have hv' : Ready a P Q := hv.congr fun e h =>
    hea e (rim_away hd.symm (show e ∈ rim g B by rwa [← hr.cover]))
  obtain ⟨b,heb,hcb⟩ := extendB a hv'
  refine ⟨b,fun e h => ?_,(hca.preserve hd heb).attach hcb hd ?_⟩
  · have h₁ : e ∉ body g A := fun ha => h ((mem_body _).mpr
      ⟨mem_union_left _ ((mem_body _).mp ha).1,mem_union_left _ ((mem_body _).mp ha).2⟩)
    have h₂ : e ∉ body g B := fun hb => h ((mem_body _).mpr
      ⟨mem_union_right _ ((mem_body _).mp hb).1,mem_union_right _ ((mem_body _).mp hb).2⟩)
    rw [heb e h₂,hea e h₁,he e (fun he => h (hz he))]
  intro r
  obtain ⟨e,hen,htrue⟩ := hc r
  have h₁ : e ∈ rim g A := hx.cover ▸ mem_union_right _ hen
  have h₂ : e ∈ rim g B := hy.cover ▸ mem_union_right _ hen
  exact ⟨e,h₁,h₂,by rw [heb e (rim_away hd h₁),hea e (rim_away hd.symm h₂),htrue]⟩

open TreeBalance

/-- There is no bound on the depth or the number of leaves. -/
theorem tree (T : BinTree V) (ht : T.DisjointSubtrees)
    (h : ∀ S ∈ T.subtrees, (rim g S).card = 6) : Accepts g T.leaves := by
  induction T with
  | leaf v => exact Accepts.one (h _ (BinTree.leaves_mem_subtrees _))
  | node a b ia ib =>
    have hc := h _ (BinTree.leaves_mem_subtrees _)
    rw [BinTree.DisjointSubtrees] at ht
    simp only [BinTree.subtrees,mem_insert,mem_union] at h
    exact (ia ht.2.1 (fun S hS => h S (.inr (.inl hS)))).split
      (ib ht.2.2 (fun S hS => h S (.inr (.inr hS)))) ht.1 hc

variable [Fintype V]

/-- A single external city closes the tree. -/
theorem Accepts.close {o : V} (h : Accepts g ({o}ᶜ)) :
    ∃ m : E → Mask, Complete g univ m := by
  have hd : Disjoint ({o}ᶜ : Finset V) {o} := disjoint_compl_left
  have hr : rim g {o} = rim g {o}ᶜ := by
    ext e
    simp only [mem_rim,mem_compl,not_iff_not]
  obtain ⟨X,Y,t,h⟩ := h
  obtain ⟨m,hm,hc⟩ := start t
  obtain ⟨n,he,hn⟩ := h m hm
  have ht : Ready n X Y := hm.congr fun e he' => he e (rim_away hd.symm
    (show e ∈ rim g {o} by rwa [hr,← t.cover]))
  have ts : Division X Y (rim g {o}) := by rwa [hr]
  have hv := complete_one (g := g) (fun _ h => ht.four ts h) (ht.even ts)
  refine ⟨n,?_⟩
  rw [show univ = ({o}ᶜ ∪ {o} : Finset V) by
    ext v; by_cases hvo : v = o <;> simp [hvo]]
  apply hn.attach hv hd
  intro r
  obtain ⟨e,hs,htrue⟩ := hc r
  have hv' : e ∈ rim g {o} := by rwa [hr]
  exact ⟨e,hs,hv',by rw [he e (rim_away hd.symm hv'),htrue]⟩

#print axioms tree
#print axioms Accepts.close

end
end RailBridge.ThirdCuts
