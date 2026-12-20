import CrossCoverage
import JunctionEstimate

/-!
# Connector cost on the two regions

Each region can use its gate at zero cost.
Each perfect matching has one edge to the first new vertex.
Thus the two regions have a total gate count of one for each matching.
-/

namespace RailJunction

open Finset RailBridge

theorem gate_sum {A : Finset Link} (ha : Cover A) :
    countSeg (region A false) (Sum.inl 0) + countSeg (region A true) (Sum.inl 0) = 1 := by
  let e : Bool × Bool → Link := fun p => liftE p.1 (gate p.2)
  have inc (p : Bool × Bool) : (cross (e p)).2 = Sum.inr false := by
    rcases p with ⟨b, _ | _⟩ <;> rfl
  obtain ⟨j, ⟨hj, hjc⟩, hj'⟩ := ha (Sum.inr false)
  have h : ∃ p, j = e p := by
    rcases j with ⟨b, i⟩ | ⟨b, c⟩
    · have hg : isGate i = true := by
        by_contra hi
        simp [cross, hi, liftV] at hjc
      simp only [isGate, decide_eq_true_eq] at hg
      rcases hg with rfl | rfl
      · exact ⟨(b,false), rfl⟩
      · exact ⟨(b,true), rfl⟩
    · simp [cross, liftV] at hjc
  obtain ⟨p, rfl⟩ := h
  have har (b c : Bool) : liftE b (gate c) ∈ A ↔ (b,c) = p := by
    refine ⟨fun hc => ?_, fun hp => by change e (b,c) ∈ A; rwa [hp]⟩
    have hbc := hj' (e (b,c)) ⟨hc, Or.inr (inc _)⟩
    simpa [e, liftE, gate, Prod.ext_iff] using hbc
  unfold countSeg
  simp_rw [mem_region]
  unfold gate at har
  simp_rw [har]
  rcases p with ⟨_ | _, _ | _⟩ <;> decide

theorem region_connected {T S : Finset Link} (hc : Connected cross (T ∪ S)) (b : Bool) :
    Connected ends (region T b ∪ insert (gate false) (region S b)) := by
  intro f hf i j
  have heq : f 0 = f 9 := hf (gate false) (by simp)
  let g : City → Bool := Sum.elim (fun p => if p.1 = b then f p.2 else f 0) (fun _ => f 0)
  have hg : ∀ e ∈ T ∪ S, g (cross e).1 = g (cross e).2 := by
    rintro (⟨b',e⟩ | ⟨b',c⟩) h
    · by_cases hb : b' = b
      · subst b'
        by_cases he : isGate e = true
        · simp [cross, he, g, liftV]
        · have hm : e ∈ region T b ∪ insert (gate false) (region S b) := by
            simp only [mem_union, mem_insert, mem_region, liftE]
            exact (mem_union.mp h).imp_right Or.inr
          simpa [cross, he, g, liftV] using hf e hm
      · by_cases he : isGate e = true <;> simp [cross, he, g, liftV, hb]
    · simp [cross, g, liftV, heq]
  simpa [g, liftV] using hc g hg (liftV b i) (liftV b j)

private theorem region_diff (A B : Finset Link) (b : Bool) :
    region (symmDiff A B) b = symmDiff (region A b) (region B b) := by
  ext e
  simp [mem_symmDiff]

private theorem gate_free (T S : Finset E) :
    total T (insert (gate false) S) = total T S := by
  have hg (P : Finset E) (hp : gate false ∉ P) : insert (gate false) S ∩ P = S ∩ P := by
    ext e
    by_cases h : e = gate false <;> simp [h, hp]
  unfold total count
  rw [hg triSet (by simp [gate, triSet]), hg (railSet 0) (by simp [gate, railSet]),
    hg (railSet 1) (by simp [gate, railSet])]

theorem cross_count
    {A B S : Finset Link} (ha : Cover A) (hb : Cover B)
    (hc : Connected cross (symmDiff A B ∪ S)) :
    118 ≤ ∑ b, total (region (symmDiff A B) b) (region S b) := by
  have h (b : Bool) := region_connected hc b
  simp_rw [region_diff] at h
  have hp (b : Bool) := pair_estimate (cover_perfect ha b) (cover_perfect hb b) (h b)
  simp_rw [gate_free] at hp
  simp only [Fintype.sum_bool, region_diff]
  have h0 := hp false
  have h1 := hp true
  have hA := gate_sum ha
  have hB := gate_sum hb
  omega

#print axioms gate_sum
#print axioms region_connected
#print axioms cross_count

end RailJunction
