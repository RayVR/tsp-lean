import GraphTrace
import ThreeConnections

/-!
# The mean cost of the two color repairs

Use the same list of connections at each price level. Count the edges
of a minimum tree above that level to obtain a bound on the rank.
-/

namespace RailBridge.Paired
open Finset
noncomputable section
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {a : E → V × V} {p : I → ℝ} {x : I → E → Bool} {S : Finset E}
    {w : E → ℝ} {k b : ℕ} {c : ℝ}

section
variable {F : Fin k → Finset E}

theorem trace_fee (ha : Connected a univ) (o : V) (hw : ∀ e, 0 ≤ w e)
    (hb : b < k) (hf : ∀ j, Connected a (S ∪ F j))
    (hcount : ∀ e, (univ.filter fun j => e ∈ F j).card ≤ b)
    (hS : ∀ e ∈ S, w e = 0) (hc : 0 ≤ c) (hc' : c ≤ 1) (hp : ∀ i, 0 ≤ p i)
    (hpair : ∀ e d, e ≠ d → (a e).1 ≠ (a e).2 → (a d).1 ≠ (a d).2 →
      ∑ i, p i * (shade (x i e) * shade (x i d)) ≤ c * ∑ i, p i) :
    (∑ i, p i * (fee a w (color (x i) true) + fee a w (color (x i) false))) ≤
      (∑ i, p i) * (c + (1-c)*((b : ℝ) / k)) * fee a w ∅ := by
  letI : Nonempty V := ⟨o⟩
  obtain ⟨T,hT,ht⟩ := fee_attained (w := w) (X := ∅) ha
  let M := (∑ i, p i) * (c + (1-c)*((b : ℝ) / k))
  have hm : 0 ≤ M := mul_nonneg (sum_nonneg fun i _ => hp i) (add_nonneg hc
    (mul_nonneg (sub_nonneg.mpr hc') (by positivity)))
  let z (e : E) := if e ∈ T then M else 0
  obtain ⟨U,hU,hcost⟩ := joint_fee_levels (S := fun m : I × Bool => color (x m.1) m.2)
    (b := z) (fun _ => ha) (fun m : I × Bool => hp m.1) w hw (by
      intro t ht P hP l hl
      let q : V → (I × Bool → V) := fun v m => l m v
      let f := Function.invFun q ∘ q
      have hv (v : V) : q (f v) = q v := Function.apply_invFun_apply
      have he (e : E) (h : e ∉ P) : f (a e).1 = f (a e).2 :=
        congrArg (Function.invFun q) (funext fun m => hl m e (.inr h) : q (a e).1 = q (a e).2)
      have hs (e) (h : e ∈ S) := he e (by simp [hP,hS e h,not_lt.mpr ht])
      have hr := trace_rank (l := l) (x := x) ha o hb hf hs hcount hc' hp
        (fun e d hed he hd => hpair e d hed (mt (congrArg f) he) (mt (congrArg f) hd))
        (fun m v => congrFun (hv v) m)
        (fun i j e h => hl (i,j) e (.inl (by simp [color,h])))
      have hle : (univ.image f).card - 1 ≤ (T ∩ P).card :=
        connected_rank_on hT f fun e h => he e (h.resolve_left (by simp))
      refine hr.trans ?_
      change M * _ ≤ ∑ e ∈ P, if e ∈ T then M else 0
      rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,nsmul_eq_mul,mul_comm M]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hm)
  have hz : (∑ e, z e * w e) = M * fee a w ∅ := by
    rw [ht,Finset.mul_sum]
    simp only [z,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  refine le_trans ?_ (hcost.trans_eq hz)
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.sum_bool,← mul_add]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (fee_le ha (hU (i,true))) (fee_le ha (hU (i,false)))) (hp i)

#print axioms trace_fee
end

/-- The graph after root deletion always has two disjoint spanning trees. -/
theorem interior_trees {g : E → Option V × Option V} (hg : Quartic g) (o : V) :
    ∃ F : Fin 2 → Finset E, (∀ j, Connected (interior g o) (∅ ∪ F j)) ∧
      ∀ e, (univ.filter fun j => e ∈ F j).card ≤ 1 := by
  letI : Nonempty V := ⟨o⟩
  simp_rw [card_filter]
  apply shared_connections (interior_connected hg o) (by decide)
  intro f _
  rw [one_mul]
  exact interior_count hg o _ f fun d hd => by simpa using hd

#print axioms interior_trees

end
end RailBridge.Paired
