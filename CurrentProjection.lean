import CyclicCurrent
import LayerMetric

/-!
# Errors on a cyclic lift

In one copy of the city set the boundary must have the specified value
only away from the root. All other copies can have arbitrary values.
A violation therefore costs at most one copy of a minimum tour.
-/

namespace RailBridge.Residues
open Finset
noncomputable section

open Layers TSPRealTours
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I] [DecidableEq I]
    {s : ℕ} {g : E → (I × V) × (I × V)} {z : E → ZMod (2*s)} {c : V → V → ℝ}

private theorem closed_projection (hs : Fintype.card V < s) (r : V) (i : I)
    (hz : ∀ v, v ≠ r → current g z (i,v) = 2)
    (f : V → Bool) (hf : ∀ e, z e ≠ 0 →
      f (project r i (g e).1) = f (project r i (g e).2)) : ∀ u v, f u = f v := by
  let U := univ.filter fun p : I × V => f (project r i p) ≠ f r
  have hu (p) (h : p ∈ U) : p.1 = i ∧ p.2 ≠ r := by
    by_cases hp : p.1 = i <;> simp [U,project,hp] at h
    exact ⟨hp,fun h' => h (congrArg f h')⟩
  have hd : s ∣ #U := by
    refine multiple_on (z := z) (g := g) ?_ ?_
    · rintro ⟨j,v⟩ hv
      obtain ⟨he,hne⟩ := hu (j,v) hv
      exact (show j = i from he).symm ▸ hz v hne
    intro e h
    simp only [U,mem_filter,mem_univ,hf e h]
  have hle : #U ≤ #(univ : Finset V) := by
    apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    intro x hx y hy he
    exact Prod.ext ((hu x hx).1.trans (hu y hy).1.symm) he
  rw [card_univ] at hle
  have he := card_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hd (hle.trans_lt hs))
  have hr (v) : f v = f r := by
    have h : (i,v) ∉ U := by simp [he]
    simpa [U,project] using h
  exact fun u v => (hr u).trans (hr v).symm

variable [Nontrivial V]

theorem current_projection (hs : Fintype.card V < s) (r : V) (i : I)
    (hz : ∀ v, v ≠ r → current g z (i,v) = 2)
    (cs : ∀ u v, c u v = c v u) (cd : ∀ u, c u u = 0)
    (ct : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      ∑ e, (copies (z e) : ℝ) * c (project r i (g e).1) (project r i (g e).2) := by
  classical
  let A := Σ e, Fin (copies (z e))
  let d (a : A) := (project r i (g a.1).1,project r i (g a.1).2)
  have hpar (f : V → ZMod 2) : (∑ a, (f (d a).1 + f (d a).2)) = 0 := by
    let b (p : I × V) := f (project r i p) + f r
    have hb (p) (h : b p ≠ 0) : current g z p = 2 := by
      rcases p with ⟨j,v⟩
      by_cases hji : j = i
      · subst j
        exact hz v (by rintro rfl; simp [b,project,CharTwo.add_self_eq_zero] at h)
      simp [b,project,hji,CharTwo.add_self_eq_zero] at h
    have he (e : E) : b (g e).1 + b (g e).2 =
        f (project r i (g e).1) + f (project r i (g e).2) := by
      unfold b
      rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    simpa only [A,d,Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      he] using even_on b hb
  have hj (f : V → Bool) (hf : ∀ a, f (d a).1 = f (d a).2) :=
    closed_projection hs r i hz f fun e h => hf ⟨e,⟨0,copies_pos h⟩⟩
  obtain ⟨l,hl,hcost⟩ := parity_tour r d hpar hj
  exact ⟨l,hl,by simpa [A,d,Fintype.sum_sigma] using hcost c cs cd ct⟩

#print axioms current_projection

def defects {W : Type} [DecidableEq W] [Fintype W] (g : E → W × W) (z : E → ZMod (2*s)) : ℕ :=
  ∑ v, if current g z v = 2 then 0 else 1

/-- The price of each violation is at most one tour. -/
theorem projection_error (hs : Fintype.card V < s) (r : V)
    (cs : ∀ u v, c u v = c v u) (cd : ∀ u, c u u = 0) (cn : ∀ u v, 0 ≤ c u v)
    (ct : ∀ u v w, c u w ≤ c u v + c v w) {C : ℝ} (hp : 0 ≤ C)
    (hc : ∀ l, IsTour r l → C ≤ pathCost c r l r) (z : E → ZMod (2*s)) :
    Fintype.card I * C ≤ (∑ e, (copies (z e) : ℝ) * price r c (g e).1 (g e).2) +
      defects g z * C := by
  let D (i : I) (v : V) : ℕ := if current g z (i,v) = 2 then 0 else 1
  let W (i : I) (e : E) := (copies (z e) : ℝ) * c (project r i (g e).1) (project r i (g e).2)
  have h (i : I) : C ≤ (∑ e, W i e) + (↑(∑ v, D i v) : ℝ) * C := by
    by_cases hz : ∀ v, v ≠ r → current g z (i,v) = 2
    · obtain ⟨l,hl,hcost⟩ := current_projection hs r i hz cs cd ct
      exact (hc _ hl).trans (hcost.trans (le_add_of_nonneg_right (by positivity)))
    push_neg at hz
    obtain ⟨v,_,hv⟩ := hz
    have hd : (1:ℝ) ≤ ∑ v, D i v := by
      have hh : 1 ≤ ∑ v, D i v := by
        apply le_trans _ (single_le_sum (f := D i) (fun _ _ => Nat.zero_le _) (mem_univ v))
        simp [D,hv]
      exact_mod_cast hh
    exact le_add_of_nonneg_of_le (sum_nonneg fun _ _ => mul_nonneg (by positivity) (cn _ _))
      (le_mul_of_one_le_left hp hd)
  have he := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib,sum_comm,← sum_mul,sum_const,card_univ,nsmul_eq_mul] at he
  simp only [defects,Fintype.sum_prod_type,price,mul_sum,Nat.cast_sum]
  simpa only [W,D,Nat.cast_sum] using he

#print axioms projection_error

end
end RailBridge.Residues
