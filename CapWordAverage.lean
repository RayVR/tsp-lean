import CapExclusiveBudget
import CapReturn

/-!
# The mean component deficit on two short words

Each visit changes with frequency two thirds. The changes in the two words
can depend on each other. Only the final two color choices are independent.
-/

namespace RailBridge.CapWord

open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V I J L : Type} [Fintype L] {U : Word I V} {W : Word J V}
    {X : L → I → Bool} {Y : L → J → Bool}

def Rates (U : Word I V) (X : L → I → Bool) : Prop :=
  ∀ i, 3 * (∑ r, if Change U (X r) i then 1 else 0) = 2 * Fintype.card L

variable [DecidableEq V] [Fintype I] {K : Finset V} {i : I}

theorem Rates.marks_at (h : Rates U X) {v : V} (hv : v ∈ K) (hu : visits U v = 1) :
    3 * (∑ r, if v ∈ marks U K (X r) then 1 else 0) = 2 * Fintype.card L := by
  obtain ⟨k,hk,he⟩ := unique_of_one hu
  simp only [marks_unique _ hv hk he]
  exact h k

private theorem all_marks (h : Rates U X) (hU : Side U K i) (hk : K.card = 3) :
    3 * (∑ r, (marks U K (X r)).card) = 6 * Fintype.card L := by
  have he (r : L) : (marks U K (X r)).card =
      ∑ v ∈ K, if v ∈ marks U K (X r) then 1 else 0 := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (marks_sub U K (X r))]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine (sum_congr rfl (fun v hv => h.marks_at hv (hU.all_unique hk v hv))).trans ?_
  simp [hk]
  omega

variable [Fintype V] [Fintype J] {j : J} {g : L → Bool → Bool → V → V}

private theorem some_marks (h : Rates U X) (hU : Side U K i) (hW : Side W K j)
    (hne : U.pos i ≠ W.pos j) (hb : ∀ r p, boundary U (X r) p = boundary W (Y r) p)
    (hg : ∀ r, Respects U W (X r) (Y r) (g r)) (hk : 2 ≤ K.card) :
    4 * Fintype.card L ≤ 3 * (∑ r, (marks U K (X r)).card) := by
  obtain ⟨v,hv,hu⟩ := hU.some_unique hk
  have he (r) : 2 * (if v ∈ marks U K (X r) then 1 else 0) ≤ (marks U K (X r)).card := by
    have hf := marked_partition hU hW hne (hb r) ((hg r) false false).1 (fun _ => 1)
    have ht := marks_card hU.card_le (marks_sub U K (X r)) hf
    split
    · have hp : 0 < (marks U K (X r)).card := card_pos.mpr ⟨v,‹_›⟩
      omega
    simp
  have hl := sum_le_sum (s := univ) (fun r _ => he r)
  rw [← mul_sum] at hl
  have := h.marks_at hv hu
  omega

/-- The shared boundary also yields the bound directly under the side hypotheses. -/
theorem mean_exclusive (h : Rates U X) (h' : Rates W Y)
    (hU : Side U K i) (hW : Side W K j) (hne : U.pos i ≠ W.pos j)
    (hall : ∀ w, w ∈ K ∨ w = U.pos i ∨ w = W.pos j)
    (hk : K.card + 2 = Fintype.card V)
    (hb : ∀ r p, boundary U (X r) p = boundary W (Y r) p)
    (hg : ∀ r, Respects U W (X r) (Y r) (g r)) :
    3 * (∑ r, ∑ b, ∑ c, deficit (g r b c)) ≤ 2 * Fintype.card V * Fintype.card L := by
  obtain ⟨u,hu⟩ := hU.opposite
  obtain ⟨v,hv⟩ := hW.opposite
  have he := sum_le_sum (s := univ) (fun r _ =>
    exclusive_budget hU hW hne hall hu hv (hb r) (hg r))
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at he
  have h₁ := h i
  have h₂ := h' j
  have hc := hU.card_le
  have hp := card_pos.mpr hU.nonempty
  rw [← hk]
  interval_cases hn : K.card
  · omega
  · have hm := some_marks h hU hW hne hb hg (by omega)
    omega
  · have hm := all_marks h hU hn
    have ha := h.marks_at hu.1 (hU.all_unique hn u hu.1)
    have hz := h.marks_at hv.1 (hU.all_unique hn v hv.1)
    simp only [gain,hn,if_true,sum_add_distrib] at he
    omega

private theorem full_of_five [Nontrivial V] (hc : Cuts U W) (hs : Fintype.card I ≤ 5)
    (hU : Function.Surjective U.pos) (ht : Fintype.card V = 5) :
    Function.Surjective W.pos := by
  intro v
  by_contra! hn
  have hh := visits_two hc hn
  have ha : ∑ _ ∈ univ.erase v, 1 ≤ ∑ u ∈ univ.erase v, visits U u :=
    sum_le_sum fun u _ => visits_pos.mpr (hU u)
  simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ v),card_univ,ht] at ha
  have := add_sum_erase univ (visits U) (mem_univ v)
  have := visits_le U univ
  omega

private theorem mean_spanning [Nonempty J] [Nontrivial V] (hc : Cuts U W)
    (hs : Fintype.card I ≤ 5) (hU : Function.Surjective U.pos) (h : Rates U X)
    (hg : ∀ r, Respects U W (X r) (Y r) (g r)) :
    3 * (∑ r, ∑ b, ∑ c, deficit (g r b c)) ≤ 2 * Fintype.card V * Fintype.card L := by
  obtain ⟨i,hi⟩ := access hc hs hU
  have ht := (Fintype.card_le_of_surjective _ hU).trans hs
  have hp := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial V)
  have h₁ := h i
  by_cases hn : Fintype.card V = 2
  · have he (r : L) :
        (∑ b, ∑ c, deficit (g r b c)) + (if Change U (X r) i then 1 else 0) ≤ 2 := by
      have ha := spanning (hg r) hU hi (a := 0) (by decide) (by simp)
      split_ifs at * <;> first | omega | tauto
    have hl := sum_le_sum (s := univ) (fun r _ => he r)
    simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at hl
    rw [hn]
    omega
  obtain ⟨k,hk⟩ := unique_position hU hs (by omega)
  have he (r : L) := spanning (hg r) hU hi
    (a := if Change U (X r) k then 1 else 0) (by split <;> decide) (by
      intro hk'
      refine ⟨fun v => if v = U.pos k then 1 else 0, ?_⟩
      rw [boundary_unique U (X r) hk]
      split
      · exact one_ne_zero
      · simp_all)
  have hh := sum_le_sum (s := univ) (fun r _ => he r)
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at hh
  have h₂ := h k
  by_cases h5 : Fintype.card V = 5
  · have hW := full_of_five hc hs hU h5
    simp only [hW,true_or,if_true,sum_const,card_univ,smul_eq_mul,h5] at hh
    rw [h5]
    omega
  have hle : (∑ r, if Change U (X r) i then 1 else 0) ≤
      ∑ r, if Function.Surjective W.pos ∨ Change U (X r) i then 1 else 0 :=
    sum_le_sum fun r _ => by split_ifs <;> first | decide | tauto
  interval_cases hcard : Fintype.card V <;> omega

/-- A label missing from the second word has two exits in the first.
Merge a return there. The second word spans the remaining labels. -/
private theorem mean_return [Nonempty I] [Nonempty J] [Nontrivial V]
    (hc : Cuts U W) (hs : Fintype.card I ≤ 5) (ht : Fintype.card J ≤ 5)
    (h : Rates U X) (h' : Rates W Y) {a : V} (ha : ∀ j, W.pos j ≠ a)
    (hg : ∀ r, Respects U W (X r) (Y r) (g r)) :
    3 * (∑ r, ∑ b, ∑ c, deficit (g r b c)) ≤ 2 * Fintype.card V * Fintype.card L := by
  obtain ⟨v,hv⟩ := exists_ne a
  have he := hc {a} (singleton_nonempty _) ⟨v,by simpa⟩
  have hz : exits W {a} = 0 := by simp [exits,ha]
  obtain ⟨k,hk,hl,hr⟩ := return_at hs (U := U) (a := a) (by omega)
  let A := {w : V // w ≠ a}
  let q := merge hk
  have hq : Function.Surjective (fold W q).pos := by
    rintro ⟨w,hw⟩
    obtain ⟨j,rfl⟩ := only_missing hc hs ha w hw
    exact ⟨j,by simp [fold,q,merge,hw]⟩
  obtain ⟨p,hp,hd⟩ := return_average hk hl hr (X := X)
    (b := fun (_ : L) (d : Bool × Bool) => d.1) (h k)
    (by intro r z; simp only [Fintype.sum_prod_type, Fintype.sum_bool]; cases z <;> simp)
    (fun r d => g r d.1 d.2) (fun r d => (hg r d.1 d.2).1)
  have hm : 3 * (∑ r, ∑ b, ∑ c, deficit (p r (b,c))) ≤
      2 * Fintype.card A * Fintype.card L := by
    cases subsingleton_or_nontrivial A with
    | inl hA =>
      have hzero (f : A → A) : deficit f = 0 :=
        Nat.sub_eq_zero_of_le ((card_le_univ _).trans (Fintype.card_le_one_iff_subsingleton.mpr hA))
      simp [hzero]
    | inr hA =>
      have hh (r) : Respects (fold W q) (fold U q) (Y r) (X r) (fun c b => p r (b,c)) :=
        fun c b => ⟨fun j hj => hp r (b,c) _ _ ((hg r b c).2 j hj),
          fun i hi => hp r (b,c) _ _ ((hg r b c).1 i hi)⟩
      refine le_trans (le_of_eq ?_) (mean_spanning (hc.fold (merge_surjective hk)).swap ht hq h' hh)
      exact congrArg (3 * ·) (sum_congr rfl fun r _ => sum_comm)
  simp only [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_bool] at hd
  have hcard : Fintype.card V = Fintype.card A + 1 := by
    have := Fintype.card_pos (α := V)
    simp only [A,Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    omega
  rw [hcard,mul_add,add_mul]
  omega

/-- Two independent fair choices on short words give mean deficit at most t/6
on t labels. The two binary boundaries can differ. -/
theorem two_word_deficit [Nonempty I] [Nonempty J]
    (hc : Cuts U W) (hs : Fintype.card I ≤ 5) (ht : Fintype.card J ≤ 5)
    (h : Rates U X) (h' : Rates W Y)
    (hg : ∀ r, Respects U W (X r) (Y r) (g r)) :
    3 * (∑ r, ∑ b, ∑ c, deficit (g r b c)) ≤ 2 * Fintype.card V * Fintype.card L := by
  cases subsingleton_or_nontrivial V with
  | inl hV =>
    have hz (f : V → V) : deficit f = 0 :=
      Nat.sub_eq_zero_of_le ((card_le_univ _).trans (Fintype.card_le_one_iff_subsingleton.mpr hV))
    simp [hz]
  | inr hV =>
    by_cases hU : Function.Surjective U.pos
    · exact mean_spanning hc hs hU h hg
    by_cases hW : Function.Surjective W.pos
    · have hs' (r) : Respects W U (Y r) (X r) (fun c b => g r b c) :=
        fun c b => ⟨(hg r b c).2,(hg r b c).1⟩
      have he := mean_spanning hc.swap ht hW h' hs'
      refine le_trans (le_of_eq ?_) he
      exact congrArg (3 * ·) (sum_congr rfl fun r _ => sum_comm)
    unfold Function.Surjective at hW
    push_neg at hW
    obtain ⟨a,ha⟩ := hW
    exact mean_return hc hs ht h h' ha hg

#print axioms two_word_deficit

end
end RailBridge.CapWord
