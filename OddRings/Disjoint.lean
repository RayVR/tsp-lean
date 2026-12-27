import OddRings.Bands
import OddRings.Intervals
import OddRings.Balance

/-!
# One failed cut in each group

Only the seven internal triples and the first exterior triple occur in
the test. The cuts from different groups have disjoint shores.
Their edge boundaries also have no common edge.
-/

namespace RailBridge.OddRing
open Finset Uniform
noncomputable section

open Branch Paired PairRank SixBlock Equiv

variable {I : Type} {p : Fin 3 → Perm I}

def triple (i : I) (s : Fin 8) (j : Fin 3) : BandEdge I :=
  Fin.cases (.inr (.inr (i,j))) (fun t => .inr (.inl (i,t,j))) s

private theorem distinct {i : I} {s t : Fin 8} {j k : Fin 3}
    (h : triple i s j = triple i t k) : s = t ∧ j = k := by
  cases s using Fin.cases <;> cases t using Fin.cases <;> simp_all [triple]

variable [DecidableEq I]

def packet (i : I) (s : Fin 8) := univ.image (triple i s)

private theorem apart (i : I) {s t : Fin 8} (h : s ≠ t) :
    Disjoint (packet i s) (packet i t) := by
  refine disjoint_left.mpr fun e he hd => ?_
  obtain ⟨a,_,rfl⟩ := mem_image.mp he
  obtain ⟨b,_,hb⟩ := mem_image.mp hd
  exact h (distinct hb).1.symm

variable [Fintype I]

def regionAt (i : I) : Finset (City I) := univ.filter (fun v => v.1.1 = i ∧ v.1.2 ≠ 7)

def sectionAt (i : I) (s t : Fin 8) : Finset (City I) :=
  univ.filter (fun v => v.1.1 = i ∧ between s t v.1.2)

private theorem count (i : I) (s t : Fin 8) :
    (sectionAt i s t).card = 9 * (∑ u, if between s t u then 1 else 0) := by
  rw [sectionAt,card_filter,Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
  rw [sum_eq_single i]
  · simp [Site]
  · intro u _ hu
    simp [hu]
  simp

private theorem external (i : I) (s t : Fin 8) : sectionAt i s t ⊆ regionAt i := by
  have h7 : between s t 7 = false := by
    simp [between,show s ≤ 7 by omega,show t ≤ 7 by omega]
  intro v hv
  obtain ⟨hu,hv⟩ := (mem_filter.mp hv).2
  exact mem_filter.mpr ⟨mem_univ _,hu,fun h => by simp [h,h7] at hv⟩

private theorem section_cut (p : Fin 3 → Perm I) (i : I) {s t : Fin 8} (h : s ≠ t) :
    border (bands p) (sectionAt i s t) = packet i s ∪ packet i t := by
  have h₀ : between s t 0 = true ↔ s = 0 ∨ t = 0 := by
    simp [between]
    omega
  have h₇ : between s t 7 = false := by
    simp [between,show s ≤ 7 by omega,show t ≤ 7 by omega]
  have hm (r : Fin 7) : between s t r.castSucc ≠ between s t r.succ ↔
      s = r.succ ∨ t = r.succ := by
    exact (by decide +kernel : ∀ r : Fin 7, ∀ s t : Fin 8, s ≠ t →
      (between s t r.castSucc ≠ between s t r.succ ↔ s = r.succ ∨ t = r.succ)) r s t h
  ext e
  rw [mem_border,mem_union]
  rcases e with ⟨⟨b,r⟩,e⟩|⟨b,r,j⟩|⟨b,j⟩
  · cases s using Fin.cases <;> cases t using Fin.cases <;>
      simp [bands,links,assembly,sectionAt,packet,triple]
  · rw [gap_ends]
    by_cases hb : b = i
    · simp [sectionAt,packet,hb,← Bool.eq_iff_iff,hm]
      cases s using Fin.cases <;> cases t using Fin.cases <;> simp [triple,eq_comm]
    cases s using Fin.cases <;> cases t using Fin.cases <;>
      simp [sectionAt,packet,hb,Ne.symm hb,triple]
  rw [order_ends]
  simp [sectionAt,packet,h₀,h₇]
  cases s using Fin.cases <;> cases t using Fin.cases <;> simp [triple,eq_comm]

theorem group_gaps (p : Fin 3 → Perm I) (i : I) (b : Bool) :
    Gaps (bands p) (regionAt i) (fun j => packet i (place b j)) := by
  constructor
  · intro j
    change (packet i (place b j)).card = 3
    rw [packet,card_image_of_injective]
    · simp
    exact fun _ _ h => (distinct h).2
  intro u v h
  have hn : place b u ≠ place b v := by simp [place,Fin.ext_iff]; omega
  refine ⟨apart _ hn,sectionAt i _ _,external _ _ _,?_,section_cut _ _ hn⟩
  rw [count,Nat.even_iff]
  clear hn h
  revert b u v
  decide

theorem fails_in_each {k : BandEdge I → Fin 4} (hp : Proper (bands p) k) (i : I) :
    ∃ S ⊆ regionAt i,
      (S.filter fun v => bipartition v = false).card =
        (S.filter fun v => bipartition v = true).card ∧
      (border (bands p) S).card = 6 ∧ (Ten.ports (bands p) bipartition S false).card = 3 ∧
      ∃ d, 2 ≤ (edges k d ∩ Ten.ports (bands p) bipartition S false).card ∧
        ((univ.filter fun e => k e ≠ d) ∩ border (bands p) S).card ≤ 2 := by
  have hn : place false 0 ≠ place true 0 := by decide
  have ho : Odd (sectionAt i (place false 0) (place true 0)).card := by
    rw [count,Nat.odd_iff]
    decide
  obtain ⟨S,hT,hS,hs,d,hd⟩ := four_on_six hp (group_gaps p i false) (group_gaps p i true)
    (apart _ hn) ho (section_cut p i hn)
  obtain ⟨ha,hb,hc⟩ := repeated_exit (bands_bipartite _) hp hS hs hd
  have := other_three k (border (bands p) S) d
  exact ⟨S,hT,ha,hs,hb,d,hc,by omega⟩

#print axioms group_gaps
#print axioms fails_in_each

theorem separate_regions {i j : I} (hne : i ≠ j) {S T : Finset (City I)}
    (hS : S ⊆ regionAt i) (hT : T ⊆ regionAt j) :
    Disjoint S T ∧ Disjoint (border (bands p) S) (border (bands p) T) := by
  have h (v w : City I) (hv : v ∈ S) (hw : w ∈ T) : v.1.1 ≠ w.1.1 :=
    fun he => hne (((mem_filter.mp (hS hv)).2.1).symm.trans
      (he.trans (mem_filter.mp (hT hw)).2.1))
  have hd : Disjoint S T := disjoint_left.mpr fun v hv hw => h v v hv hw rfl
  refine ⟨hd,disjoint_left.mpr fun e he he' => ?_⟩
  have hp : (bands p e).1.1.1 = (bands p e).2.1.1 ∨ (bands p e).2.1.2 = 7 := by
    rcases e with ⟨⟨a,r⟩,e⟩|⟨a,r,b⟩|⟨a,b⟩
    · exact Or.inl rfl
    · rw [gap_ends]
      exact Or.inl rfl
    rw [order_ends]
    exact Or.inr rfl
  have hu : ∀ R : Finset (City I), e ∈ border (bands p) R →
      (bands p e).1 ∈ R ∨ (bands p e).2 ∈ R := by
    intro R hr
    by_contra! hn
    simp [mem_border,hn] at hr
  rcases hu S he with hf|hf <;> rcases hu T he' with hg|hg
  · exact disjoint_left.mp hd hf hg
  · exact (mem_filter.mp (hT hg)).2.2 (hp.resolve_left (h _ _ hf hg))
  · exact (mem_filter.mp (hS hf)).2.2 (hp.resolve_left (Ne.symm (h _ _ hf hg)))
  exact disjoint_left.mp hd hf hg

#print axioms separate_regions

end
end RailBridge.OddRing
