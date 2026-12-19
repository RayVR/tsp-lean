import CubicTight
import PartitionCharge

/-!
# The cost of a connection between cycles

Only cuts between full cycles of the complement of the matching constrain the connection.
A uniform list of perfect matchings excludes all cuts of size three from this test.
-/

namespace Hexagon

open Finset RailBridge

variable {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] (w : Wiring V E)

/-- A budget of k at the vertices permits small cuts. -/
theorem connect_cycles (P : Finset E) (k : ℕ) (hk : 0 < k)
    (hcon : Connected w.ends univ)
    (a : V → ℕ) (ha : ∑ v, a v ≤ k)
    (hb : ∀ f : V → Bool, PathSubtour.Nonconstant f →
      (∀ e ∉ P, f (w.ends e).1 = f (w.ends e).2) →
      k ≤ boundary w.ends f + ∑ v ∈ univ.filter (fun x => f x = true), a v)
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ T : Finset E, Connected w.ends (Pᶜ ∪ T) ∧
      (k : ℝ) * (∑ e ∈ T, c e) ≤ 2 * ∑ e ∈ P, c e := by
  let b (e : E) := if e ∈ P then 2 / (k : ℝ) else 0
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hb0 (e) : 0 ≤ b e := by unfold b; split <;> positivity
  have hpb : PartitionBounds (fun _ : Unit => w.ends) (fun _ => Pᶜ) (fun _ => 1) b := by
    intro Q g hg
    let t := g ()
    let X := univ.filter fun e => t (w.ends e).1 ≠ t (w.ends e).2
    have hx : X ⊆ P ∩ Q := by
      intro e he
      have hne := (mem_filter.mp he).2
      refine mem_inter.mpr ⟨?_,?_⟩
      · exact Classical.byContradiction fun hn => hne (hg () e (.inl (mem_compl.mpr hn)))
      exact Classical.byContradiction fun hn => hne (hg () e (.inr hn))
    have hn : k * ((univ.image t).card - 1) ≤ 2 * X.card := by
      by_cases ht : 1 < (univ.image t).card
      · have hpe := partition_edges w.ends t k a (by
          intro j hj hother
          obtain ⟨u,_,hu⟩ := mem_image.mp hj
          obtain ⟨v,hv⟩ := hother
          have h := hb (fun x => decide (t x = j)) ⟨u,v,by simp [hu,hv]⟩ (by
            intro e he
            have h' : t (w.ends e).1 = t (w.ends e).2 :=
              hg () e (.inl (mem_compl.mpr he))
            simp only [h'])
          rw [card_filter]
          simpa [boundary,jump,ne_eq,ite_not] using h) ht
        change k * (univ.image t).card ≤ 2 * X.card + _ at hpe
        have hi : k * ((univ.image t).card - 1) + k = k * (univ.image t).card := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel ht.le]
        omega
      rw [Nat.sub_eq_zero_of_le (by omega),mul_zero]
      exact Nat.zero_le _
    simp only [Fintype.sum_unique, one_mul]
    have hn' : (k : ℝ) * (((univ.image t).card - 1 : ℕ) : ℝ) ≤ 2 * (X.card : ℝ) := by
      exact_mod_cast hn
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show X ⊆ Q from hx.trans inter_subset_right) (fun e _ _ => hb0 e))
    have hsum : (∑ e ∈ X, b e) = (X.card : ℝ) * (2 / k) := by
      rw [show (∑ e ∈ X, b e) = ∑ _e ∈ X, 2 / (k : ℝ) from
        sum_congr rfl fun e he => if_pos (mem_inter.mp (hx he)).1, sum_const, nsmul_eq_mul]
    rw [hsum, ← mul_div_assoc, le_div_iff₀ hk']
    simpa [mul_comm,t] using hn'
  obtain ⟨T,ht,hp⟩ := joint_fee (fun _ => hcon) (fun _ => by norm_num) hpb c hc
  have hsum : (∑ e, b e * c e) = 2 / (k : ℝ) * ∑ e ∈ P, c e := by
    simp only [b,ite_mul,zero_mul,sum_ite_mem,univ_inter,mul_sum]
  rw [hsum,div_mul_eq_mul_div] at hp
  simp only [Fintype.sum_unique,one_mul] at hp
  exact ⟨T (),ht (),by simpa only [mul_comm] using (le_div_iff₀ hk').mp hp⟩

#print axioms connect_cycles

end Hexagon
