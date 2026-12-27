import GirthPrice.Growth
import TenCutSizes
import PartSix

/-!
# Two cuts in a shortest factor cycle

Remove two specified edges of a cycle whose length equals the girth.
The two parts each have one fewer internal edge than vertices.
Both removed edges cross between the parts.
-/

namespace RailBridge.FactorSwap
open Finset Uniform
noncomputable section

open Paired PairRank

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {n : ℕ} {X Y : Finset E} {A B : Finset V} {v : V}

/-- No nonempty set of fewer than n vertices contains a cycle. -/
def Girth (g : E → V × V) (n : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → S.card < n → (inside g S).card < S.card

/-- The degree sum of a spanning factor of degree two. -/
def Two (g : E → V × V) (X : Finset E) : Prop :=
  ∀ q : V → ℕ, (∑ e ∈ X, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v

/-- No edge of the specified factor leaves the set. -/
def Closed (g : E → V × V) (X : Finset E) (A : Finset V) : Prop :=
  ∀ e ∈ X, (g e).1 ∈ A ↔ (g e).2 ∈ A

def cell (g : E → V × V) (X : Finset E) (v : V) := (clusters g X univ).part v

theorem cell_mem (g : E → V × V) (X : Finset E) (v : V) :
    cell g X v ∈ (clusters g X univ).parts :=
  (clusters g X univ).part_mem.mpr (mem_univ v)

theorem mem_cell (g : E → V × V) (X : Finset E) (v : V) : v ∈ cell g X v :=
  (clusters g X univ).mem_part_self.mpr (mem_univ v)

theorem cell_closed (g : E → V × V) (X : Finset E) (v : V) : Closed g X (cell g X v) := by
  have hd := (mem_clusters.mp (cell_mem g X v)).2.2.2
  rw [across_full] at hd
  exact fun e he => by_contra fun hn => disjoint_left.mp hd he (mem_border.mpr hn)

theorem Closed.contains (hc : Closed g X A) (hv : v ∈ A) : cell g X v ⊆ A := by
  intro u hu
  have h := (mem_part.mp hu).2.2 (fun x => decide (x ∈ A))
    (fun e he => by simp [hc e (mem_inter.mp he).1])
  simpa [hv] using h

omit [Fintype V] [DecidableEq E] in
theorem Closed.inside_of_border (hc : Closed g X A) (hb : B ⊆ A)
    {e : E} (he : e ∈ X) (h : e ∈ border g B) : e ∈ inside g A := by
  rw [mem_inside,hc e he]
  have hf := mem_border.mp h
  have h1 : (g e).1 ∈ B → (g e).2 ∈ A := fun h => (hc e he).mp (hb h)
  have h2 : (g e).2 ∈ B → (g e).2 ∈ A := fun h => hb h
  tauto

theorem Two.volume (hX : Two g X) (B : Finset V) :
    2 * B.card = 2 * (X ∩ inside g B).card + (X ∩ border g B).card := by
  let q (v : V) := if v ∈ B then 1 else 0
  have hq : (∑ v, q v) = B.card := by simp [q]
  rw [← hq,← hX]
  rw [← filter_mem_eq_inter,← filter_mem_eq_inter,card_filter,card_filter,mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : (g e).1 ∈ B <;> by_cases k : (g e).2 ∈ B <;> simp [q,h,k]

theorem Two.closed_edges (hX : Two g X) (hc : Closed g X A) :
    (X ∩ inside g A).card = A.card := by
  have h : X ∩ border g A = ∅ := eq_empty_iff_forall_not_mem.mpr fun e he =>
    (mem_border.mp (mem_inter.mp he).2) (hc e (mem_inter.mp he).1)
  have hh := hX.volume A
  rw [h,card_empty] at hh
  omega

theorem Girth.lower (hg : Girth g n) (hX : Two g X) (ha : A.Nonempty)
    (hc : Closed g X A) : n ≤ A.card := by
  by_contra! h
  exact not_lt_of_ge (card_le_card (inter_subset_right : X ∩ inside g A ⊆ inside g A))
    ((hg A ha h).trans_eq (hX.closed_edges hc).symm)

theorem Girth.cut_two (hg : Girth g n) (hX : Two g X) (ha : A.Nonempty) (hs : A.card < n) :
    2 ≤ (X ∩ border g A).card := by
  have h := (card_le_card (inter_subset_right : X ∩ inside g A ⊆ inside g A)).trans_lt (hg A ha hs)
  have := hX.volume A
  omega

variable {e f : E}

omit [Fintype V] in
theorem Closed.other (hc : Closed g X A) (hB : B ⊆ A) :
    X ∩ border g (A \ B) = X ∩ border g B := by
  ext a
  simp only [mem_inter,mem_border,mem_sdiff]
  by_cases h : a ∈ X
  · rw [hc a h]
    have h1 : (g a).1 ∈ B → (g a).2 ∈ A := fun h' => (hc a h).mp (hB h')
    have h2 : (g a).2 ∈ B → (g a).2 ∈ A := fun h' => hB h'
    tauto
  simp [h]

theorem Girth.sides (hg : Girth g n) (hX : Two g X) (hc : Closed g X A)
    (ha : A.card ≤ n) (he : e ∈ X ∩ inside g A) (hf : f ∈ X ∩ inside g A) (hne : e ≠ f) :
    ∃ S ⊆ A, X ∩ border g S = {e,f} ∧ (g e).1 ∈ S ∧ (g e).2 ∈ A \ S := by
  have heA := mem_inside.mp (mem_inter.mp he).2
  have hcard : ({e,f} : Finset E).card = 2 := by simp [hne]
  have hcut : ¬ Joins g (X \ {e,f}) A := by
    intro hj
    have h := selected_connected_edges ⟨_,heA.1⟩ hj
    have hsub : ({e,f} : Finset E) ⊆ X ∩ inside g A :=
      insert_subset he (singleton_subset_iff.mpr hf)
    have heq : (X \ {e,f}) ∩ inside g A = (X ∩ inside g A) \ {e,f} := by
      ext; simp only [mem_inter,mem_sdiff]; tauto
    rw [heq,card_sdiff hsub,hX.closed_edges hc,hcard] at h
    have ht := card_le_card hsub
    rw [hX.closed_edges hc,hcard] at ht
    omega
  rw [joins_iff_cut] at hcut
  push_neg at hcut
  obtain ⟨S,hs,hsub,hd⟩ := hcut
  have hbound : X ∩ border g S ⊆ {e,f} := by
    intro a hh
    obtain ⟨hx,hb⟩ := mem_inter.mp hh
    exact by_contra fun hn => disjoint_left.mp hd (mem_sdiff.mpr ⟨hx,hn⟩)
      (mem_inter.mpr ⟨hc.inside_of_border hsub.1 hx hb,hb⟩)
  have hboth := eq_of_subset_of_card_le hbound (hcard.le.trans
    (hg.cut_two hX hs ((card_lt_card hsub).trans_le ha)))
  have h₁ : e ∈ X ∩ border g S := hboth.symm ▸ mem_insert_self e {f}
  have h₂ := mem_border.mp (mem_inter.mp h₁).2
  by_cases h : (g e).1 ∈ S
  · exact ⟨S,hsub.1,hboth,h,mem_sdiff.mpr ⟨heA.2,by tauto⟩⟩
  exact ⟨A \ S,sdiff_subset,(hc.other hsub.1).trans hboth,
    mem_sdiff.mpr ⟨heA.1,h⟩,mem_sdiff.mpr ⟨heA.2,by simp only [mem_sdiff]; tauto⟩⟩

#print axioms Girth.sides

end
end RailBridge.FactorSwap
