import ChordTable

/-!
# Parity at the initial corner

Each walk uses the unit edge.
If the two side counts have the same parity, the other edges have a total count of two or more.
Their mean count is at most four thirds.
-/

namespace ChordLift

open Finset FractionalCuts RailBridge.Subdivision

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}
    {k : ℕ} {f : Fin (3*k) → V → V → ℕ} {m a b : V}

theorem Cover.diag (hf : Cover x k f) (hx : SubtourFeasible x) (j : Fin (3*k)) (u : V) :
    f j u u = 0 := by
  have hz := hf.bound u u
  rw [hx.diag_zero,mul_zero] at hz
  have hh : (∑ i, f i u u) ≤ 0 := by exact_mod_cast hz
  exact Nat.eq_zero_of_le_zero ((single_le_sum (f := fun i => f i u u)
    (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hh)

theorem Cover.degree_even (hf : Cover x k f) (hx : SubtourFeasible x) (h : Corner m a b)
    (j : Fin (3*k)) (u : V) : Even (∑ v, f j u v) := by
  let g : V → Bool := fun v => decide (v = u)
  have hnc : PathSubtour.Nonconstant g := by
    by_cases hu : u = m
    · exact ⟨u,a,by simp [g,hu,h.ma.symm]⟩
    exact ⟨u,m,by simp [g,Ne.symm hu]⟩
  have he := (hf.cut j g hnc).2
  have ht : univ.filter (fun v => g v = true) = {u} := by ext; simp [g]
  have hz : univ.filter (fun v => g v = false) = univ.erase u := by ext; simp [g]
  rw [railCut,ht,hz,sum_singleton] at he
  rwa [← add_sum_erase univ _ (mem_univ u),hf.diag hx,zero_add]

omit [DecidableEq V] in
theorem Cover.half (hf : Cover x k f) (ha : x m a = 1/2) :
    (∑ j, f j m a) ≤ 2*k := by
  have he := hf.bound m a
  rw [ha,show 4 * (k : ℝ) * (1/2) = 2*k by ring] at he
  exact_mod_cast he

theorem Cover.different (hf : Cover x k f) (hx : SubtourFeasible x) (h : Corner m a b)
    (ha : x m a = 1/2) (hb : x m b = 1/2) (hu : ∃ u, x m u = 1) :
    2*k ≤ (univ.filter fun j => f j m a % 2 ≠ f j m b % 2).card := by
  obtain ⟨u,hu⟩ := hu
  let S := (univ.erase a).erase b
  have hs {A : Type} [AddCommMonoid A] (w : V → A) :
      (∑ v, w v) = w a + (w b + ∑ v ∈ S, w v) := by
    rw [← add_sum_erase univ w (mem_univ a),← add_sum_erase (univ.erase a) w
      (mem_erase.mpr ⟨h.ab.symm,mem_univ b⟩)]
  have huS : u ∈ S := by
    have hua : u ≠ a := by intro e; rw [e,ha] at hu; norm_num at hu
    have hub : u ≠ b := by intro e; rw [e,hb] at hu; norm_num at hu
    simp [S,hua,hub]
  have hS : (∑ v ∈ S, x m v) = 1 := by
    have he := hx.row_sum m
    rw [hs,ha,hb] at he
    linarith
  let z := fun j => ∑ v ∈ S, f j m v
  have htot : (∑ j, z j) ≤ 4*k := by
    have ht := sum_le_sum (s := S) (fun v _ => hf.bound m v)
    rw [← mul_sum,hS,mul_one,← Nat.cast_sum,sum_comm] at ht
    exact_mod_cast ht
  let D := fun j => f j m a % 2 ≠ f j m b % 2
  have hlo (j) : 2 ≤ z j + if D j then 1 else 0 := by
    have hp : 0 < z j := (hf.unit j _ _ hu).trans_le
      (single_le_sum (f := f j m) (fun _ _ => Nat.zero_le _) huS)
    have he := hf.degree_even hx h j m
    rw [hs,Nat.even_iff] at he
    change (f j m a + (f j m b + z j)) % 2 = 0 at he
    simp only [D]
    split <;> omega
  have ht := sum_le_sum (s := univ) (fun j _ => hlo j)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    sum_boole] at ht
  change (3*k)*2 ≤ (∑ j, z j) + (univ.filter D).card at ht
  change 2*k ≤ (univ.filter D).card
  omega

#print axioms Cover.different

end
end ChordLift
