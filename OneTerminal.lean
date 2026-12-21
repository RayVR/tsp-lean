import StarAllowance

/-!
# One vertex with isolation weight below the limit

Give each other vertex the full isolation weight.
The test on the singleton partition then implies all partition bounds.
-/

namespace RailBridge
open Finset
noncomputable section

variable {I V E : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {g : E → V × V} {S : I → Finset E} {p : I → ℝ} {t : ℝ} {A : I → Finset V}

theorem rank_of_singletons (a : V)
    (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ i, ∀ e ∈ S i, (g e).1 ≠ (g e).2 → (g e).1 ∉ A i ∧ (g e).2 ∉ A i)
    (hs : ∀ v, v ≠ a → (∑ i, if v ∈ A i then p i else 0) = t)
    (hr : ∀ f : I → V → V, (∀ i, ∀ e ∈ S i, f i (g e).1 = f i (g e).2) →
      (∑ i, p i * (((univ.image (f i)).card - 1 : ℕ) : ℝ)) ≤
        ((Fintype.card V : ℝ) - 1) * t) :
    RankBound g S p t := by
  classical
  rw [rank_iff_paths (singleton_nonempty a) hp ha (fun v hv => hs v (by simpa using hv))]
  refine ⟨?_,by intro α _ h f _ _; simp⟩
  intro i hi v hv hn z hz
  refine ⟨a,mem_singleton_self _,?_⟩
  by_contra hne
  let K (j) := (A j).erase a
  let f (j : I) (w : V) := if w ∈ K j then w else if j = i ∧ z w ≠ z a then v else a
  have hf (j) (e) (he : e ∈ S j) : f j (g e).1 = f j (g e).2 := by
    by_cases heq : (g e).1 = (g e).2
    · rw [heq]
    obtain ⟨hl,hr'⟩ := ha j e he heq
    by_cases hj : j = i
    · subst j
      simp [f,K,hl,hr',hz e he]
    simp [f,K,hl,hr',hj]
  have hh (j) : insert a (K j) ⊆ univ.image (f j) := by
    intro w hw
    refine mem_image.mpr ⟨w,mem_univ _,?_⟩
    rcases mem_insert.mp hw with rfl|hw
    · simp [f]
    · exact if_pos hw
  have heq : (∑ j, p j * ((K j).card : ℝ)) = ((Fintype.card V : ℝ) - 1) * t := by
    have hu : ((univ.erase a).card : ℝ) = Fintype.card V - (1:ℝ) := by
      rw [card_erase_of_mem (mem_univ a),card_univ,Nat.cast_sub]
      · simp
      · exact Fintype.card_pos_iff.mpr ⟨a⟩
    rw [← hu,← nsmul_eq_mul,← sum_const]
    refine Eq.trans ?_ (sum_congr rfl fun w hw => hs w (mem_erase.mp hw).1)
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    congr 3
    ext w
    simp [K]
  refine (not_lt_of_ge ((hr f hf).trans heq.ge)) (sum_lt_sum ?_ ?_)
  · intro j _
    have hc := card_le_card (hh j)
    rw [card_insert_of_not_mem (show a ∉ K j by simp [K])] at hc
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (hp j)
  · refine ⟨i,mem_univ i,mul_lt_mul_of_pos_left (Nat.cast_lt.mpr ?_) hi⟩
    have hv' : v ∈ univ.image (f i) := mem_image.mpr ⟨v,mem_univ _,by simp [f,hne]⟩
    have hnv : v ∉ insert a (K i) := by simp [K,hn,show v ≠ a by simpa using hv]
    have hc := card_le_card (insert_subset hv' (hh i))
    rw [card_insert_of_not_mem hnv,card_insert_of_not_mem (show a ∉ K i by simp [K])] at hc
    omega

#print axioms rank_of_singletons
end
end RailBridge

namespace RailBridge.Paired
open Finset
noncomputable section

variable {I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    {g : E → Option V × Option V} {x : I → E → Bool} {p : I → ℝ}

/-- For one terminal, the edge test and the color rank test are equivalent. -/
theorem edge_iff_color_at_limit (hg : Quartic g) (hp : ∀ i, 0 ≤ p i) (a r : V)
    (hs : ∀ v, v ≠ a → (∑ j : I × Bool, if ∀ d ∈ star g (some v), x j.1 d ≠ j.2
      then p j.1 else 0) = 1/3) :
    EdgeRank (interior g r) p x ↔ ColorRank (interior g r) p x := by
  refine ⟨?_,ColorRank.edge hg r⟩
  intro hr
  let P := univ.filter fun d => (interior g r d).1 ≠ (interior g r d).2
  apply rank_of_singletons a (g := interior g r)
    (S := fun j : I × Bool => color (x j.1) j.2) (p := fun j => p j.1) (t := 1/3)
    (A := fun j => univ.filter fun v => ∀ d ∈ star g (some v), x j.1 d ≠ j.2)
    (fun j => hp j.1) (fun j => incident_color g r (x j.1) j.2)
    (fun v hv => by simpa using hs v hv)
  intro f hf
  refine (hr P f (fun j d hd => ?_)).trans_eq ?_
  · rcases hd with hm|hm
    · exact hf j d hm
    · have he : (interior g r d).1 = (interior g r d).2 := by simpa [P] using hm
      exact congrArg (f j) he
  · have hP : (P.card : ℝ) + 2 = 2 * (Fintype.card V : ℝ) := by
      exact_mod_cast interior_nonloops hg r
    rw [sum_const,nsmul_eq_mul]
    linarith

#print axioms edge_iff_color_at_limit
end
end RailBridge.Paired

namespace RailBridge.Paired
open Finset
noncomputable section

variable {I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    {g : E → Option V × Option V} {x : I → E → Bool} {p : I → ℝ} {r : V}
    {e : Fin 4 → E}

/-- If the root always has a split, the only terminal has the two colors in each positive sample. -/
theorem EdgeRank.terminal_active (hg : Quartic g) (he : Ports g e)
    (hp : ∀ i, 0 ≤ p i) (hr : EdgeRank (interior g r) p x)
    (h0 : (∑ i, if cutState (x i ∘ e) = 0 then p i else 0) = 0) (a : V)
    (hs : ∀ v, v ≠ a → (∑ j : I × Bool, if ∀ d ∈ star g (some v), x j.1 d ≠ j.2
      then p j.1 else 0) = 1/3) :
    ∀ i, 0 < p i → ∀ c, ∃ d ∈ star g (some a), x i d = c := by
  have h := hr.star_allowance hg he hp
  let q (v : V) (j : I × Bool) := if ∀ d ∈ star g (some v), x j.1 d ≠ j.2
    then p j.1 else 0
  change ∑ v, ∑ j, q v j ≤ _ at h
  have hsum : (∑ v ∈ univ.erase a, ∑ j, q v j) = ((Fintype.card V : ℝ) - 1) / 3 := by
    rw [sum_congr rfl (fun v hv => show ∑ j, q v j = 1/3 from hs v (mem_erase.mp hv).1),
      sum_const,card_erase_of_mem (mem_univ a),card_univ,nsmul_eq_mul,
      Nat.cast_sub (show 1 ≤ Fintype.card V from Fintype.card_pos_iff.mpr ⟨a⟩)]
    norm_num
    ring
  rw [h0,add_zero,← add_sum_erase _ _ (mem_univ a),hsum] at h
  have ha := le_of_add_le_add_right (show (∑ j, q a j) + ((Fintype.card V : ℝ) - 1) / 3 ≤
      0 + ((Fintype.card V : ℝ) - 1) / 3 by simpa using h)
  intro i hi c
  by_contra! hno
  have hl := single_le_sum (f := q a) (fun j _ => show 0 ≤ q a j by
    unfold q; split; exact hp _; exact le_rfl) (mem_univ (i,c))
  have heq : q a (i,c) = p i := if_pos hno
  rw [heq] at hl
  exact not_le_of_gt hi (hl.trans ha)

#print axioms EdgeRank.terminal_active
end
end RailBridge.Paired
