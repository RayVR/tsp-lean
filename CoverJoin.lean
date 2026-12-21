import CopyShore
import ThroughAtom

/-!
# A parity correction that visits a specified set

The initial edges connect the complement of `Q`.
Each vertex of `Q` has weight four, all to that complement.
Both copies must meet the complement in the matching.
Thus the same correction gives even degrees and connects the graph.
-/

namespace FractionalCuts

open Finset TSPRealTours RailBridge OddMatching

/-- A parity identity forces an edge at each copy. -/
private theorem copy_incident {V E : Type} [Fintype V] [Fintype E]
    (d : E → V × V)
    (h : ∀ f : V → ZMod 2, (∑ e, (f (d e).1 + f (d e).2)) = ∑ v, f v)
    (v : V) : ∃ e, (d e).1 = v ∨ (d e).2 = v := by
  classical
  by_contra! hn
  have hz := h fun i => if i = v then 1 else 0
  simp [fun e => (hn e).1, fun e => (hn e).2] at hz

theorem cover_join {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype E]
    (d : E → V × V) (Q : Finset V)
    (ha : ∀ e, (d e).1 ∉ Q ∧ (d e).2 ∉ Q)
    (hc : ∀ f : V → Bool, (∀ e, f (d e).1 = f (d e).2) →
      ∀ i ∉ Q, ∀ j ∉ Q, f i = f j)
    (z : V → V → ℝ) (hs : ∀ i j, z i j = z j i) (hd : ∀ i, z i i = 0)
    (hp : ∀ i j, 0 ≤ z i j) (hq : ∀ i ∈ Q, (∑ j, z i j) = 4)
    (hz : ∀ i ∈ Q, ∀ j ∈ Q, z i j = 0)
    (hcut : ∀ g : V → Bool, Odd (univ.filter fun e => g (d e).1 ≠ g (d e).2).card →
      2 ≤ cutWeight z (univ.filter fun v => g v))
    (r : V) (c : V → V → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q t, c p t ≤ c p q + c q t) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (∑ e, c (d e).1 (d e).2) + objective c z / 2 := by
  classical
  obtain ⟨S, _, hsum, hodd⟩ := odd_endpoint_set d
  obtain ⟨m, hm, hr, hmQ, hpar, hodd'⟩ := terminal_copies z S
  have hf (U : Finset V) (hu : Odd (∑ i ∈ U, m i)) : 2 ≤ cutWeight z U := by
    have h := hcut (fun v => decide (v ∈ U)) ((hodd U).mp ((hodd' U).mp hu))
    simpa using h
  obtain ⟨Y, hY, hcost⟩ := copy_matching z hs hd hp m hm hr hf
  have he (i) (hi : i ∈ Q) : (∑ j, z i j) = 2 * m i := by
    have hn : i ∉ S := by
      intro h
      have ho := hsum fun w => if w = i then 1 else 0
      have h₁ (e) : (d e).1 ≠ i := fun h' => (ha e).1 (h' ▸ hi)
      have h₂ (e) : (d e).2 ≠ i := fun h' => (ha e).2 (h' ▸ hi)
      simp [h₁, h₂, h] at ho
    rw [hq i hi, hmQ i hn (hq i hi)]
    norm_num
  have hv := copy_no_internal z m Y hY hcost Q he hz
  have cn (u v : V) : 0 ≤ c u v := by linarith [cz u, ct u v u, cs v u]
  obtain ⟨J, _, a, hp', hout, hw⟩ := through_atom hY (fun p => p.1 ∈ Q) hv
    (fun p q => c p.1 q.1) (fun _ _ => cs _ _) (fun _ _ => cn _ _)
  rw [hcost c cz] at hw
  let b (j : J) := ((a j).1.1, (a j).2.1)
  let t := Sum.elim d b
  have hev (f : V → ZMod 2) : (∑ e, (f (t e).1 + f (t e).2)) = 0 := by
    have hh := (hp' fun p => f p.1).trans ((hpar f).trans (hsum f).symm)
    simp only [t, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hh]
    exact (show ∀ x : ZMod 2, x + x = 0 by decide) _
  have hconn (f : V → Bool) (ht : ∀ e, f (t e).1 = f (t e).2) (i j) : f i = f j := by
    have reach (u : V) : ∃ v ∉ Q, f u = f v := by
      by_cases hu : u ∈ Q
      · let p : Σ v, Fin (m v) := ⟨u, 0, by have := hm u; omega⟩
        obtain ⟨e, he | he⟩ := copy_incident a hp' p
        · refine ⟨(a e).2.1, hout e (by rw [he]; exact hu), ?_⟩
          exact (congrArg (fun q => f q.1) he.symm).trans (ht (.inr e))
        · refine ⟨(a e).1.1, fun h => hout e h (by rw [he]; exact hu), ?_⟩
          exact (congrArg (fun q => f q.1) he.symm).trans (ht (.inr e)).symm
      · exact ⟨u, hu, rfl⟩
    obtain ⟨u, hu, hi⟩ := reach i
    obtain ⟨v, hv, hj⟩ := reach j
    exact hi.trans ((hc f (fun e => ht (.inl e)) u hu v hv).trans hj.symm)
  obtain ⟨l, hl, hm'⟩ := parity_tour r t hev hconn
  refine ⟨l, hl, (hm' c cs cz ct).trans ?_⟩
  simp only [Fintype.sum_sum_type, t, b, Sum.elim_inl, Sum.elim_inr]
  exact add_le_add le_rfl hw

#print axioms cover_join

end FractionalCuts
