import CapWordCuts

/-!
# The shared labels when each word has one exclusive label

There are at most three shared labels. With three, each occurs one time
in each word. Two must be adjacent in each word.
-/

namespace RailBridge.CapWord
open Finset
noncomputable section

variable {V I J : Type} [DecidableEq V] [Fintype I] [Fintype J]
    {U : Word I V} {W : Word J V} {K : Finset V} {i : I} {j : J}

/-- Only the label at i is exclusive to this word. The adjacent labels belong to K. -/
structure Side (U : Word I V) (K : Finset V) (i : I) : Prop where
  small : Fintype.card I ≤ 5
  repeated : 2 ≤ visits U (U.pos i)
  outside : U.pos i ∉ K
  inside : ∀ k, U.pos k ≠ U.pos i → U.pos k ∈ K
  covers : ∀ v ∈ K, ∃ k, U.pos k = v
  before : U.pos (U.next.symm i) ∈ K
  after : U.pos (U.next i) ∈ K

theorem Side.nonempty (h : Side U K i) : K.Nonempty := ⟨_,h.after⟩

theorem Side.count (h : Side U K i) :
    ∑ v ∈ K, visits U v ≤ 3 := by
  have ht := visits_le U (insert (U.pos i) K)
  rw [sum_insert h.outside] at ht
  have := h.repeated
  have := h.small
  omega

theorem Side.card_le (h : Side U K i) : K.card ≤ 3 := by
  have he : ∑ _ ∈ K, 1 ≤ ∑ v ∈ K, visits U v :=
    sum_le_sum fun v hv => visits_pos.mpr (h.covers v hv)
  simpa using he.trans h.count

theorem Side.some_unique (h : Side U K i) (hk : 2 ≤ K.card) :
    ∃ v ∈ K, visits U v = 1 := by
  by_contra! hn
  have he : ∑ _ ∈ K, 2 ≤ ∑ v ∈ K, visits U v := by
    apply sum_le_sum
    intro v hv
    have := visits_pos.mpr (h.covers v hv)
    have := hn v hv
    omega
  simp only [sum_const, smul_eq_mul] at he
  have := h.count
  omega

theorem Side.all_unique (h : Side U K i) (hk : K.card = 3) :
    ∀ v ∈ K, visits U v = 1 := by
  intro v hv
  have hf : ∑ _ ∈ K.erase v, 1 ≤ ∑ w ∈ K.erase v, visits U w :=
    sum_le_sum fun w hw => visits_pos.mpr (h.covers w (mem_of_mem_erase hw))
  simp only [sum_const, smul_eq_mul, mul_one,card_erase_of_mem hv,hk] at hf
  have ha := add_sum_erase K (visits U) hv
  have := h.count
  have := visits_pos.mpr (h.covers v hv)
  omega

theorem Side.adjacent (h : Side U K i) (hk : K.card = 3) :
    ∃ k, U.pos k ∈ K ∧ U.pos (U.next k) ∈ K ∧ U.pos k ≠ U.pos (U.next k) := by
  have hc : 3 ≤ ∑ k, if U.pos k ∈ K then 1 else 0 := by
    rw [← card_filter,← visits_sum, sum_congr rfl (h.all_unique hk)]
    simp [hk]
  have hn := Equiv.sum_comp U.next (fun k => if U.pos k ∈ K then 1 else 0)
  have hp : ∃ k, U.pos k ∈ K ∧ U.pos (U.next k) ∈ K := by
    by_contra! ha
    have hl : (∑ k, if U.pos k ∈ K then 1 else 0) +
        (∑ k, if U.pos (U.next k) ∈ K then 1 else 0) ≤ Fintype.card I := by
      rw [← sum_add_distrib]
      refine (sum_le_sum (g := fun _ => (1 : ℕ)) ?_).trans (by simp)
      intro k _
      specialize ha k
      split_ifs <;> first | decide | tauto
    have := h.small
    omega
  obtain ⟨k,hk₁,hk₂⟩ := hp
  refine ⟨k,hk₁,hk₂,?_⟩
  intro he
  obtain ⟨a,_,ha⟩ := unique_of_one (h.all_unique hk _ hk₁)
  have hfix := (ha k rfl).trans (ha (U.next k) he.symm).symm
  classical
  have hi : i ≠ k := by rintro rfl; exact h.outside hk₁
  have hb := U.cyclic (fun r => if r = k then 1 else 0) (by
    intro r
    have hr : U.next r = k ↔ r = k := by
      conv => lhs; rhs; rw [hfix]
      exact U.next.injective.eq_iff
    simp only [hr]) i k
  simp [hi] at hb

variable [Fintype V]

theorem two_exclusive [Nonempty I] [Nonempty J] [Nontrivial V]
    (hc : Cuts U W) (hs : Fintype.card I ≤ 5) (ht : Fintype.card J ≤ 5)
    (hU : ¬ Function.Surjective U.pos) (hW : ¬ Function.Surjective W.pos) :
    ∃ (K : Finset V) (i : I) (j : J), Side U K i ∧ Side W K j ∧
      U.pos i ≠ W.pos j ∧ (∀ v, v ∈ K ∨ v = U.pos i ∨ v = W.pos j) ∧
      K.card + 2 = Fintype.card V := by
  unfold Function.Surjective at hU hW
  push_neg at hU hW
  obtain ⟨x,hx⟩ := hW
  obtain ⟨y,hy⟩ := hU
  obtain ⟨i,rfl,hi⟩ := access_of_missing hc hs hx
  obtain ⟨j,rfl,hj⟩ := access_of_missing hc.swap ht hy
  let K := (univ.erase (U.pos i)).erase (W.pos j)
  have hk (v : V) : v ∈ K ↔ v ≠ W.pos j ∧ v ≠ U.pos i := by simp [K]
  have h₁ (a : I) (ha : ∃ b, W.pos b = U.pos a) : U.pos a ∈ K := by
    obtain ⟨b,hb⟩ := ha
    exact (hk _).mpr ⟨hy a,hb ▸ hx b⟩
  have h₂ (b : J) (hb : ∃ a, U.pos a = W.pos b) : W.pos b ∈ K := by
    obtain ⟨a,ha⟩ := hb
    exact (hk _).mpr ⟨ha ▸ hy a,hx b⟩
  refine ⟨K,i,j,⟨hs,visits_two hc hx,by simp [hk],?_,?_,h₁ _ hi.2.2,h₁ _ hi.2.1⟩,
    ⟨ht,visits_two hc.swap hy,by simp [hk],?_,?_,h₂ _ hj.2.2,h₂ _ hj.2.1⟩,hy i,?_,?_⟩
  · exact fun a ha => (hk _).mpr ⟨hy a,ha⟩
  · exact fun v hv => hj.1 v ((hk v).mp hv).1
  · exact fun b hb => (hk _).mpr ⟨hb,hx b⟩
  · exact fun v hv => hi.1 v ((hk v).mp hv).2
  · intro v
    rw [hk]
    tauto
  have hm : W.pos j ∈ univ.erase (U.pos i) := by simp [hx j]
  unfold K
  have h₃ := card_erase_add_one hm
  have h₄ := card_erase_add_one (mem_univ (U.pos i))
  rw [card_univ] at h₄
  omega

end
end RailBridge.CapWord
