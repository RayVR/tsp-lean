import GraphicPairExchange
import BundleRepair
import EulerBasis

/-!
# Three parity choices for two spanning orders

The first choice connects all labels. Its complement does so too.
For an even number of labels the exchange changes the parity at
some labels on each path. This gives two further choices of odd
size. Each label changes parity in two of the three choices.
-/

namespace RailBridge.Bundle

open Finset Binary Paired Uniform
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V] {g : E → V × V}

/-- Parity of the edges of S at v. -/
def hit (g : E → V × V) (S : Finset E) (v : V) : 𝔽 :=
  ∑ e ∈ star g v, if e ∈ S then 1 else 0

theorem hit_sdiff (g : E → V × V) {A S : Finset E} (h : A ⊆ S) (v : V) :
    hit g (S \ A) v = hit g A v + hit g S v := by
  unfold hit
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases he : e ∈ A
  · simp [he,h he,CharTwo.add_self_eq_zero]
  simp [he]

variable [Fintype V]

private theorem hit_sum (g : E → V × V) (S : Finset E) :
    ∑ v, hit g S v = 0 := by
  simpa [hit,Binary.diff] using
    star_boundary (g := g) (fun e => if e ∈ S then 1 else 0) (fun _ => 1)

theorem hit_boundary {S : Finset E} (h : Connected g S)
    (a : V) (z : V → 𝔽) (hz : ∑ v, z v = 1) :
    ∃ A ⊆ S, ∀ v, hit g A v = z v + if v = a then 1 else 0 := by
  let q (v : V) := z v + if v = a then 1 else 0
  have hq (u : V → 𝔽) (hu : ∀ e ∈ univ \ Sᶜ, Binary.diff g u e = 0) :
      ∑ v, q v * u v = 0 := by
    have he := Turns.label_const h u
      (fun e he => sub_eq_zero.mp (hu e (by simp [he])))
    calc
      _ = (∑ v, q v) * u a := by
        rw [sum_mul]
        exact sum_congr rfl fun v _ => by rw [he v a]
      _ = 0 := by simp [q,sum_add_distrib,hz,CharTwo.add_self_eq_zero]
  obtain ⟨y,hy,hb⟩ := marked_boundary (g := g) Sᶜ q hq
  refine ⟨selected y, ?_, ?_⟩
  · intro e he
    by_contra hn
    exact (mem_filter.mp he).2 (hy e (mem_compl.mpr hn))
  intro v
  have he (e : E) : (if e ∈ selected y then 1 else 0 : 𝔽) = y e := by
    simp only [selected,mem_filter,mem_univ,true_and]
    exact (show ∀ a : 𝔽, (if a ≠ 0 then 1 else 0) = a by decide) _
  unfold hit
  simp_rw [he]
  rw [← star_value,hb]
  simp [q]

variable [Nonempty V]

private theorem exchanged {L : Finset E} (hl : Connected g L) (hr : Connected g Lᶜ)
    (hs : L.card + 1 = Fintype.card V) (ht : Lᶜ.card + 1 = Fintype.card V)
    (hn : 2 ≤ Fintype.card V) :
    ∃ T, Connected g T ∧ Connected g Tᶜ ∧
      (∀ v, hit g (T ∩ Lᶜ) v = hit g (L \ T) v) ∧ hit g (L \ T) ≠ 0 := by
  obtain ⟨y,_,ha,hb,_,hf,hg⟩ := tree_exchange hn hl hr hs ht
  let x : E → 𝔽 := fun e => if e ∈ L then 1 else 0
  have he (e) : (if e ∈ L \ selected y then 1 else 0 : 𝔽) = (x * (x + y)) e := by
    simp only [x, Pi.mul_apply, Pi.add_apply, mem_sdiff, selected, mem_filter,
      mem_univ, true_and, not_not]
    by_cases h : e ∈ L
    · simp only [h, true_and, if_true, one_mul]
      exact (show ∀ a : 𝔽, (if a = 0 then 1 else 0) = 1 + a by decide) _
    simp [h]
  have hd (e) : (if e ∈ selected y ∩ Lᶜ then 1 else 0 : 𝔽) =
      (x + y) e + (x * (x + y)) e := by
    simp only [x, Pi.mul_apply, Pi.add_apply, mem_inter, selected, mem_filter,
      mem_univ, true_and,mem_compl]
    by_cases h : e ∈ L
    · simp [h,CharTwo.add_self_eq_zero]
    simp only [h,not_false_eq_true,and_true,if_false,zero_add,zero_mul,add_zero]
    exact (show ∀ a : 𝔽, (if a ≠ 0 then 1 else 0) = a by decide) _
  refine ⟨selected y,ha,hb,?_,?_⟩
  · intro v
    unfold hit
    simp_rw [hd,he]
    have hf' : ∑ e ∈ star g v, (x + y) e = 0 := Turns.flow_stars.mp hf v
    rw [sum_add_distrib,hf',zero_add]
  intro hz
  apply hg
  rw [Turns.flow_stars]
  intro v
  have h := congrFun hz v
  unfold hit at h
  simp_rw [he] at h
  exact h

/-- In choice zero the two exterior bits on either path agree.
In the other two choices they differ. Each label has two odd choices. -/
theorem profiles {L : Finset E} (hl : Connected g L) (hr : Connected g Lᶜ)
    (hs : L.card + 1 = Fintype.card V) (ht : Lᶜ.card + 1 = Fintype.card V) :
    ∃ (T : Finset E) (p : Fin 3 → V → 𝔽), Connected g T ∧ Connected g Tᶜ ∧
      (∀ v, hit g (T ∩ Lᶜ) v = p 0 v) ∧ (∀ v, hit g (L \ T) v = p 0 v) ∧
      (∀ j, j ≠ 0 → ∑ v, p j v = 1) ∧
      (∀ v, (∑ j, if p j v = 1 then 1 else 0 : ℕ) = 2) := by
  by_cases ho : ∑ _ : V, (1 : 𝔽) = 1
  · refine ⟨L,fun j _ => if j = 0 then 0 else 1,hl,hr,?_,?_,?_,?_⟩
    · simp [hit]
    · simp [hit]
    · intro j hj
      simpa [hj] using ho
    intro v
    simp [Fin.sum_univ_three]
  have hn : 2 ≤ Fintype.card V := by
    have hpos := Fintype.card_pos (α := V)
    by_contra! h
    exact ho (by simp [show Fintype.card V = 1 from by omega])
  obtain ⟨T,ha,hb,hd,hz⟩ := exchanged hl hr hs ht hn
  let z := hit g (L \ T)
  have he : ∑ v, z v = 0 := hit_sum g _
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hz
  have hw' : z w = 1 := (show ∀ x : 𝔽, x ≠ 0 → x = 1 by decide) _ hw
  have h₀ : ∑ _ : V, (1 : 𝔽) = 0 := (show ∀ x : 𝔽, x ≠ 1 → x = 0 by decide) _ ho
  let p : Fin 3 → V → 𝔽 := ![z,fun v => 1 + z v + if v = w then 1 else 0,
    fun v => 1 + if v = w then 1 else 0]
  refine ⟨T,p,ha,hb,hd,fun _ => rfl,?_,?_⟩
  · intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · change ∑ v, (1 + z v + if v = w then 1 else 0) = 1
      rw [sum_add_distrib,sum_add_distrib,he,h₀]
      simp
    change ∑ v : V, ((1 : 𝔽) + if v = w then 1 else 0) = 1
    rw [sum_add_distrib,h₀]
    simp
  intro v
  rw [Fin.sum_univ_three]
  rcases (show ∀ a : 𝔽, a = 0 ∨ a = 1 by decide) (z v) with hv | hv
  · have hn : v ≠ w := by rintro rfl; simp [hv] at hw'
    simp [p,hv,hn]
  by_cases hn : v = w <;> simp [p,hv,hn,hw',CharTwo.add_self_eq_zero]

#print axioms profiles

end
end RailBridge.Bundle
