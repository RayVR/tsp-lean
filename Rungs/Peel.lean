import Rungs.Core

/-!
# Delete one block and keep the rest connected
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}

def UniformOn (g : E → V × V) (U : Finset V) : Prop :=
  ∀ f : V → Bool, (∀ e, (g e).1 ∈ U → (g e).2 ∈ U → f (g e).1 = f (g e).2) →
    ∀ x ∈ U, ∀ y ∈ U, f x = f y

omit [DecidableEq E] in
theorem connected_part (hc : Connected g univ) (k : ℕ) (hk : k ≤ Fintype.card V) :
    ∃ U : Finset V, U.card = k ∧ UniformOn g U := by
  induction k with
  | zero => exact ⟨∅,rfl,by simp [UniformOn]⟩
  | succ k ih =>
    by_cases hz : k = 0
    · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
      exact ⟨{v},by simp [hz],by simp [UniformOn]⟩
    obtain ⟨U,hu,hU⟩ := ih (by omega)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Uᶜ).card by rw [card_compl,hu]; omega)
    have hy' := mem_compl.mp hy
    have he : ∃ e, ¬ ((g e).1 ∈ U ↔ (g e).2 ∈ U) := by
      by_contra! hn
      have h := hc (fun v => decide (v ∈ U)) (fun e _ => by simp [hn e]) x y
      simp [hx,hy'] at h
    obtain ⟨e,he⟩ := he
    have extend (u v : V) (hu' : u ∈ U) (hv : v ∉ U) (hed : g e = (u,v) ∨ g e = (v,u)) :
        ∃ W : Finset V, W.card = k+1 ∧ UniformOn g W := by
      refine ⟨insert v U,by simp [hv,hu],?_⟩
      intro f hf
      have h₀ := hU f fun i h₁ h₂ => hf i (mem_insert_of_mem h₁) (mem_insert_of_mem h₂)
      have h₁ : f v = f u := by
        have h := hf e
        rcases hed with he'|he' <;> simp [he',hu'] at h
        · exact h.symm
        exact h
      have h₂ (z) (hz : z ∈ insert v U) : f z = f u := by
        rcases mem_insert.mp hz with rfl|h
        · exact h₁
        exact h₀ _ h _ hu'
      exact fun i hi j hj => (h₂ _ hi).trans (h₂ _ hj).symm
    by_cases h : (g e).1 ∈ U
    · exact extend _ _ h (fun h' => he (iff_of_true h h')) (.inl rfl)
    exact extend _ _ (Classical.byContradiction fun h' => he (iff_of_false h h')) h (.inr rfl)

omit [DecidableEq E] in
theorem keep_rest (hc : Connected g univ) (r : V) :
    ∃ x : V, UniformOn g (univ.erase x) := by
  have hs : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  obtain ⟨U,hu,hU⟩ := connected_part hc (Fintype.card V - 1) (by omega)
  have h : (Uᶜ).card = 1 := by rw [card_compl,hu]; omega
  obtain ⟨x,hx⟩ := card_eq_one.mp h
  have h' : U = univ.erase x := by
    ext v
    have hv := Finset.ext_iff.mp hx v
    simpa using not_iff_not.mpr hv
  exact ⟨x,h' ▸ hU⟩

omit [DecidableEq E] in
theorem Core.connected (hg : Core g) : Connected g univ := by
  intro f hf i j
  by_contra hn
  have h := hg.cuts f ⟨i,j,hn⟩
  have he (e) : f (g e).1 = f (g e).2 := hf e (mem_univ _)
  simp [boundary,jump,he] at h

#print axioms keep_rest

def endsOf (g : E → V × V) (e : E) : Finset V := {(g e).1,(g e).2}

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem Perfect.pair_eq (hm : Perfect g M) {e i : E} (he : e ∈ M) (hi : i ∈ M)
    {v : V} (hx : v ∈ endsOf g e) (hy : v ∈ endsOf g i) : e = i := by
  apply (hm v).unique
  · exact ⟨he,by simpa [endsOf,eq_comm] using hx⟩
  exact ⟨hi,by simpa [endsOf,eq_comm] using hy⟩

theorem protected_pair (hm : Perfect g M) (hg : Core g) (r : V) :
    ∃ e ∈ M, UniformOn g (endsOf g e)ᶜ := by
  have h (v : V) : ∃ e : ↥M, v ∈ endsOf g e := by
    obtain ⟨e,⟨he,he'⟩,_⟩ := hm v
    exact ⟨⟨e,he⟩,by simpa [endsOf,eq_comm] using he'⟩
  choose m hmem using h
  have he (e : ↥M) (v : V) : m v = e ↔ v ∈ endsOf g e := by
    refine ⟨fun h => h ▸ hmem v,fun hv => ?_⟩
    exact Subtype.ext (hm.pair_eq (m v).property e.property (hmem v) hv)
  let G : E → ↥M × ↥M := fun e => (m (g e).1,m (g e).2)
  have hG : Connected G univ := by
    intro f hf i j
    have h' (e : ↥M) : m (g e).1 = e := (he _ _).mpr (by simp [endsOf])
    simpa only [h'] using hg.connected (fun v => f (m v)) (fun e => hf e) (g i).1 (g j).1
  obtain ⟨e,hU⟩ := keep_rest hG (m r)
  refine ⟨e,e.property,?_⟩
  intro f hf
  let F (i : ↥M) := f (g i).1
  have hv (v : V) : m v ∈ univ.erase e ↔ v ∈ (endsOf g e)ᶜ := by simp [he]
  have hF (v : V) (ha : v ∈ (endsOf g e)ᶜ) : F (m v) = f v := by
    have hn := (mem_erase.mp ((hv v).mpr ha)).1
    have ht (x : V) (hx : x ∈ endsOf g (m v)) : x ∈ (endsOf g e)ᶜ := by
      rw [← hv,mem_erase,(he _ _).mpr hx]
      exact ⟨hn,mem_univ _⟩
    have h' := hf (m v) (ht _ (by simp [endsOf])) (ht _ (by simp [endsOf]))
    have h'' : v = (g (m v)).1 ∨ v = (g (m v)).2 := by simpa [endsOf] using hmem v
    unfold F
    exact h''.elim (fun h => congrArg f h.symm) (fun h => h'.trans (congrArg f h.symm))
  have hu := hU F (by
    intro i hi hj
    have hu := (hv _).mp hi
    have hw := (hv _).mp hj
    exact (hF _ hu).trans ((hf i hu hw).trans (hF _ hw).symm))
  intro x hx y hy
  exact (hF x hx).symm.trans ((hu _ ((hv x).mpr hx) _ ((hv y).mpr hy)).trans (hF y hy))

#print axioms protected_pair

omit [DecidableEq E] in
theorem Core.cut_count (hg : Core g) (U : Finset V) :
    boundary g (fun v => decide (v ∈ U)) +
      2 * (univ.filter fun i => (g i).1 ∈ U ∧ (g i).2 ∈ U).card = 3 * U.card := by
  have h := hg.regular fun v => if v ∈ U then 1 else 0
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one] at h
  simp only [Nat.cast_id] at h
  unfold boundary
  rw [← h,card_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hu : (g e).1 ∈ U <;> by_cases hv : (g e).2 ∈ U <;> simp [hu,hv,jump]

theorem Core.simple (hg : Core g) {e i : E}
    (hu : (g i).1 ∈ endsOf g e) (hv : (g i).2 ∈ endsOf g e) : i = e := by
  by_contra hn
  have hp : (endsOf g e).card = 2 := by simp [endsOf,hg.loopless]
  have h := hg.cut_count (endsOf g e)
  have h' := hg.pair _ hp
  have hle : 2 ≤ (univ.filter fun j => (g j).1 ∈ endsOf g e ∧ (g j).2 ∈ endsOf g e).card := by
    have hh : ({i,e} : Finset E) ⊆
        univ.filter fun j => (g j).1 ∈ endsOf g e ∧ (g j).2 ∈ endsOf g e := by
      intro j hj
      rcases mem_insert.mp hj with rfl|hje
      · exact mem_filter.mpr ⟨mem_univ _,hu,hv⟩
      rw [mem_singleton.mp hje]
      simp [endsOf]
    simpa [hn] using card_le_card hh
  omega

#print axioms Core.simple

end
end RailBridge.Rungs
