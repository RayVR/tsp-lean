import LinkCuts.Orient
import LinkCuts.Parity

/-!
# Balanced orientations for specified groups inside connected blocks

Split each vertex into two vertices according to the internal
parity correction. In each block the chosen links form the full
boundary of one set of split vertices.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {p : E → V} {R Y : Finset E}

omit [Fintype V] in
theorem half_boundary (hp : ∀ e, e ∈ star g (p e)) (hr : R ⊆ border g S)
    (hy : R ⊆ Y) (hu : Y ⊆ R ∪ inside g S)
    (hd : ∀ v ∈ S, 2 * (Y.filter fun e => p e = v).card = (star g v ∩ Y).card) :
    2 * endCount R p S = R.card := by
  have hb : Y ∩ border g S = R := by
    refine Subset.antisymm (fun e he => ?_) (subset_inter hy hr)
    obtain ⟨he,hb⟩ := mem_inter.mp he
    exact (mem_union.mp (hu he)).resolve_right fun h =>
      mem_border.mp hb (iff_of_true (mem_inside.mp h).1 (mem_inside.mp h).2)
  have hc : Y ∩ contacts g S = Y := by
    apply inter_eq_left.mpr
    intro e he
    rcases mem_union.mp (hu he) with h|h
    · exact border_contacts g S (hr h)
    exact mem_contacts.mpr ⟨(star_ends.mp (hp e)).1,.inl (mem_inside.mp h).1⟩
  have ha := sum_congr (s₁ := Y) rfl fun e _ => contact_ends g S e
  rw [sum_add_distrib,← mul_sum,sum_comm] at ha
  simp only [sum_boole,filter_mem_eq_inter,Nat.cast_id,hb,hc] at ha
  have ht := sum_congr (s₁ := S) rfl hd
  rw [← mul_sum,endCount_sum] at ht
  simp_rw [inter_comm (star g _) Y] at ht
  rw [← ht] at ha
  have he : Y \ (Y.filter fun e => p e ∈ S) = R \ (R.filter fun e => p e ∈ S) := by
    ext e
    have hi (h : e ∈ inside g S) : p e ∈ S := by
      rcases (star_ends.mp (hp e)).2 with h'|h'
      · exact h' ▸ (mem_inside.mp h).1
      exact h' ▸ (mem_inside.mp h).2
    simp only [mem_sdiff,mem_filter]
    have hh : e ∈ Y → e ∈ R ∨ e ∈ inside g S := fun h => mem_union.mp (hu h)
    have := @hy e
    tauto
  have hs (X : Finset E) := card_sdiff_add_card_eq_card (filter_subset (fun e => p e ∈ S) X)
  have hu := hs Y
  rw [he] at hu
  have hw := hs R
  unfold endCount at *
  omega

/-- At each vertex select any even set of incident edges. The
orientation balances this set and the whole star at every vertex. -/
theorem vertex_groups (hd : ∀ v, (star g v).card = 4)
    (hn : ∀ e, (g e).1 ≠ (g e).2) (U : V → Finset E)
    (he : ∀ v, Even (star g v ∩ U v).card) :
    ∃ p : E → V, (∀ e, e ∈ star g (p e)) ∧
      (∀ v, (univ.filter fun e => p e = v).card = 2) ∧
      ∀ v, 2 * ((U v).filter fun e => p e = v).card = (star g v ∩ U v).card := by
  let T v := star g v ∩ U v
  have ht (v) : T v ⊆ star (Prod.map id id ∘ g) v := by
    simpa using (show T v ⊆ star g v from inter_subset_left)
  obtain ⟨p,q,h,hb,hc⟩ := orient_groups hd ht he
  have hu : changes g id = univ := by ext; simp [changes,hn]
  have hp (e) : e ∈ star g (p e) := by
    have ha := h e (by rw [hu]; exact mem_univ _)
    exact star_ends.mpr ⟨hn e,ha.imp (fun h => h.1.symm) (fun h => h.1.symm)⟩
  refine ⟨p,hp,fun v => ?_,fun v => ?_⟩
  · have ha := h.link_count v
    rw [← hb,hu] at ha
    simp only [endCount,mem_block,id_eq,show Prod.map id id ∘ g = g from rfl,hd] at ha
    omega
  have hw : (T v).filter (fun e => p e = v) = (U v).filter fun e => p e = v := by
    ext e
    by_cases hy : p e = v
    · simp [T,hy,show e ∈ star g v by rw [← hy]; exact hp e]
    simp [hy]
  rw [← hw]
  exact hc v

omit [Fintype I] in
/-- In each connected block choose an even set of its links. One
balanced orientation gives each set as many tails as heads inside
its block. The choices at the two ends can be independent. -/
theorem boundary_groups (hd : ∀ v, (star g v).card = 4)
    (hn : ∀ e, (g e).1 ≠ (g e).2) (hj : ∀ i, Joins g univ (block l i))
    {T : I → Finset E} (ht : ∀ i, T i ⊆ star (Prod.map l l ∘ g) i)
    (he : ∀ i, Even (T i).card) :
    ∃ p : E → V, (∀ e, e ∈ star g (p e)) ∧
      (∀ v, (univ.filter fun e => p e = v).card = 2) ∧
      ∀ i, 2 * ((T i).filter fun e => l (p e) = i).card = (T i).card := by
  have hs (i) : T i ⊆ border g (block l i) := by rw [← star_links]; exact ht i
  choose Y hy hu hc using fun i => inside_parity (hj i) (hs i) (he i)
  obtain ⟨p,hp,hb,hw⟩ := vertex_groups hd hn (fun v => Y (l v))
    (fun v => hc (l v) v (mem_block.mpr rfl))
  refine ⟨p,hp,hb,fun i => ?_⟩
  have hh (v) (hv : v ∈ block l i) :
      2 * ((Y i).filter fun e => p e = v).card = (star g v ∩ Y i).card := by
    simpa only [mem_block.mp hv] using hw v
  simpa only [endCount,mem_block] using half_boundary hp (hs i) (hy i) (hu i) hh

#print axioms boundary_groups

end
end RailBridge.SixBlock
