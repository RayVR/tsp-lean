import CapRowPrice
import RailPairings

/-!
# Degree two before any exchange

The contribution of each path is a linear expression in the three counts
of its row. The balance equation cancels the contributions at the tips.
-/

namespace RailBridge.Subdivision.Triangles

open Finset

variable {I : Type} {n : ℕ} {R : Equiv.Perm (I × Bool)}

theorem sum_legs (R : Equiv.Perm (I × Bool)) (c : City I (n+2) → City I (n+2) → ℝ) (i : I) :
    (∑ t ∈ range (n+2), leg R c i (t+1)) = steps c i := by
  rw [sum_range]
  exact sum_congr rfl fun t _ =>
    congrArg₂ c (word_city R i t.castSucc) (word_city R i t.succ)

theorem sum_jumps (R : Equiv.Perm (I × Bool)) (c : City I (n+2) → City I (n+2) → ℝ) (i : I) :
    (∑ t ∈ range (n+1), jump R c i (t+1)) = skips c i := by
  rw [sum_range]
  exact sum_congr rfl fun t _ =>
    congrArg₂ c (word_city R i t.castSucc.castSucc) (word_city R i t.succ.succ)

theorem ends_cost (R : Equiv.Perm (I × Bool)) (c : City I (n+2) → City I (n+2) → ℝ)
    (hs : ∀ v w, c v w = c w v) (i : I) :
    leg R c i 0 = c (tip _ (i,false)) (tip _ (R (i,false))) ∧
    leg R c i (n+3) = c (tip _ (i,true)) (tip _ (R (i,true))) ∧
    leg R c i 1 = c (tip _ (i,false)) (inner n (i,false)) ∧
    leg R c i (n+2) = c (tip _ (i,true)) (inner n (i,true)) ∧
    jump R c i 0 = c (inner n (i,false)) (tip _ (R (i,false))) ∧
    jump R c i (n+2) = c (inner n (i,true)) (tip _ (R (i,true))) := by
  have h0 : word R n i 1 = tip _ (i,false) := by simp [word,tip]
  have h1 : word R n i 2 = inner n (i,false) := by
    rw [word,dif_pos (by omega)]
    rfl
  have h2 : word R n i (n+2) = inner n (i,true) := word_city R i (Fin.last (n+1)).castSucc
  have h3 : word R n i (n+3) = tip _ (i,true) := word_city R i (Fin.last (n+2))
  have hq : word R n i 0 = tip _ (R (i,false)) := rfl
  simp only [leg,jump,hq,zero_add,h0,h1,h2,h3,word_top,hs (tip _ (R (i,false))),
    hs (inner n (i,true)) (tip _ (i,true)),and_self]

private theorem trim_ends (f : ℕ → ℝ) (m : ℕ) :
    (∑ t ∈ range (m+2), f t) = (∑ t ∈ range m, f (t+1)) + f 0 + f (m+1) := by
  rw [sum_range_succ,sum_range_succ' f m]

namespace CapRow

variable (d : CapRow R)

theorem price_eq (c : City I (n+2) → City I (n+2) → ℝ)
    (hs : ∀ v w, c v w = c w v) (i : I) :
    d.price c i = d.u i * steps c i + (1 - (d.u i : ℝ)) * skips c i +
      ∑ b : Bool, ((d.x (i,b) : ℝ) * c (tip _ (i,b)) (tip _ (R (i,b))) +
        d.y (i,b) * c (inner n (i,b)) (tip _ (R (i,b))) +
        (1 - d.u i - d.y (i,b) : ℝ) * c (tip _ (i,b)) (inner n (i,b))) := by
  have hleg (t : ℕ) (ht : t ∈ range n) : d.straight n i (t+1+1) = d.u i := by
    simp only [straight]
    rw [mem_range] at ht
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have hjump (t : ℕ) (ht : t ∈ range (n+1)) :
      d.across n i (t+1) = 1 - d.u i := by
    unfold across
    rw [mem_range] at ht
    rw [if_neg (by omega),if_neg (by omega)]
  have he : (∑ t ∈ range n, leg R c i (t+1+1)) =
      steps c i - leg R c i 1 - leg R c i (n+2) := by
    rw [← sum_legs R,trim_ends (fun t => leg R c i (t+1)) n]
    ring
  obtain ⟨ha,hb,hc,hd,hf,hg⟩ := ends_cost R c hs i
  rw [price,Fintype.sum_bool,trim_ends _ (n+2),trim_ends _ n,trim_ends _ (n+1)]
  have hh : (∑ t ∈ range n, (d.straight n i (t+1+1) : ℝ) * leg R c i (t+1+1)) =
      d.u i * (∑ t ∈ range n, leg R c i (t+1+1)) := by
    rw [mul_sum]
    exact sum_congr rfl fun t ht => by rw [hleg t ht]
  have hi : (∑ t ∈ range (n+1), (d.across n i (t+1) : ℝ) * jump R c i (t+1)) =
      (1 - (d.u i : ℝ)) * skips c i := by
    rw [← sum_jumps R,mul_sum]
    exact sum_congr rfl fun t ht => by rw [hjump t ht,Nat.cast_sub (d.unit _),Nat.cast_one]
  rw [hh,he,hi]
  simp only [ha,hb,hc,hd,hf,hg,zero_add]
  simp [straight,across,Nat.cast_sub (d.short _),show 1 ≠ n + 3 by omega,
    show 1 ≠ n + 2 by omega]
  ring

variable [Fintype I]

/-- Count each city twice, including a tip reached by a double use. -/
theorem degree (w : City I (n+2) → ℝ) :
    (∑ i, d.price (fun v z => w v + w z) i) = 2 * ∑ v, w v := by
  let a (p : I × Bool) := ((d.x p : ℝ) + d.y p) * w (tip _ (R p))
  have hb (p : I × Bool) :
      (d.x p : ℝ) + (d.x (R.symm p) + (d.y (R.symm p) : ℝ)) = d.u p.1 + (d.y p : ℝ) := by
    exact_mod_cast d.balance p
  have hstep (i) : d.price (fun v z => w v + w z) i =
      2 * (∑ t, w (i,t)) + ∑ b : Bool, (a (i,b) - a (R.symm (i,b))) := by
    rw [d.price_eq _ (fun _ _ => add_comm _ _),Fintype.sum_bool,Fintype.sum_bool]
    have h0 := hb (i,false)
    have h1 := hb (i,true)
    dsimp only at h0 h1
    simp only [a,Equiv.apply_symm_apply]
    linear_combination
      (d.u i : ℝ) * step_degrees w i + (1 - (d.u i : ℝ)) * skip_degrees w i +
      w (tip _ (i,false)) * h0 + w (tip _ (i,true)) * h1
  simp_rw [hstep]
  rw [sum_add_distrib,← mul_sum,Fintype.sum_prod_type,
    ← Fintype.sum_prod_type (fun p : I × Bool => a p - a (R.symm p)),
    sum_sub_distrib,R.symm.sum_comp a,sub_self,add_zero]

#print axioms degree

end CapRow
end RailBridge.Subdivision.Triangles
