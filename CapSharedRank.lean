import CapWordBoundary

/-!
# The rank gain on the shared labels

Two marked labels agree in every partition. If there are three labels,
a selected side opposite a mark forces all three labels to agree.
-/

namespace RailBridge.CapWord

open Finset

noncomputable section

local notation "𝔽" => ZMod 2

variable {V I J : Type} [DecidableEq V] {K M : Finset V} {U : Word I V} {W : Word J V}
    {x : I → Bool} {y : J → Bool} {g : Bool → Bool → V → V}

def shared (K : Finset V) (g : V → V) : ℕ := (K.image g).card - 1

/-- With three shared labels the word has a side opposite v. -/
def Opposite (U : Word I V) (K : Finset V) (v : V) : Prop :=
  v ∈ K ∧ (K.card = 3 → ∃ k, U.pos k ≠ U.pos (U.next k) ∧
    v ≠ U.pos k ∧ v ≠ U.pos (U.next k) ∧ K = {v,U.pos k,U.pos (U.next k)})

theorem Side.opposite [Fintype I] {i : I} (h : Side U K i) : ∃ v, Opposite U K v := by
  by_cases hk : K.card = 3
  · obtain ⟨k,ha,hb,hab⟩ := h.adjacent hk
    have hsub : ({U.pos k,U.pos (U.next k)} : Finset V) ⊆ K :=
      insert_subset ha (singleton_subset_iff.mpr hb)
    have hs : ({U.pos k,U.pos (U.next k)} : Finset V) ⊂ K := by
      refine ⟨hsub, fun h' => ?_⟩
      have := card_le_card h'
      simp [hk,hab] at this
    obtain ⟨v,hv,hout⟩ := exists_of_ssubset hs
    simp only [mem_insert,mem_singleton,not_or] at hout
    refine ⟨v,hv,fun _ => ⟨k,hab,hout.1,hout.2,?_⟩⟩
    exact (eq_of_subset_of_card_le (insert_subset hv hsub)
      (by simp [hk,hout.1,hout.2,hab])).symm
  obtain ⟨v,hv⟩ := h.nonempty
  exact ⟨v,hv,fun he => (hk he).elim⟩

private theorem shared_lt {f : V → V} (hm : M ⊆ K)
    (hc : M.card = 2) (he : ∀ a ∈ M, ∀ b ∈ M, f a = f b) :
    shared K f + 2 ≤ K.card := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
  have ha : a ∈ ({a,b} : Finset V) := by simp
  have hb : b ∈ ({a,b} : Finset V) := by simp
  have hk : 2 ≤ K.card := by simpa [hab] using card_le_card hm
  have hl : (K.image f).card < K.card := by
    apply lt_of_le_of_ne card_image_le
    intro heq
    exact hab (card_image_iff.mp heq (hm ha) (hm hb) (he a ha b hb))
  unfold shared
  omega

private theorem shared_zero {f : V → V} {v a b : V} (hm : M ⊆ K)
    (hc : M.card = 2) (he : ∀ a ∈ M, ∀ b ∈ M, f a = f b) (hv : v ∈ M)
    (hk : K = {v,a,b}) (hab : f a = f b) : shared K f = 0 := by
  have ht : 1 < M.card := by omega
  obtain ⟨w,hw,hwv⟩ := exists_mem_ne ht v
  have hg := he v hv w hw
  have hmem := hm hw
  rw [hk] at hmem
  simp only [mem_insert,mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact (hwv h).elim
  · subst w
    simp [shared,hk,hg,hab]
  subst w
  simp [shared,hk,hg,hab]

private theorem four_pairs (d : Bool → Bool → ℕ)
    (h : ∀ b c, d b c ≤ 1) (p q : Prop) [Decidable p] [Decidable q]
    (hp : p → ∃ b, ∀ c, d b c = 0) (hq : q → ∃ c, ∀ b, d b c = 0) :
    2 * (∑ b, ∑ c, d b c) + 3 * ((if p then 1 else 0) + (if q then 1 else 0)) ≤ 8 := by
  have h₁ := h false false
  have h₂ := h false true
  have h₃ := h true false
  have h₄ := h true true
  simp only [Fintype.sum_bool]
  by_cases ha : p
  · obtain ⟨b,hb⟩ := hp ha
    have hb₁ := hb false
    have hb₂ := hb true
    by_cases hc : q
    · obtain ⟨c,hd⟩ := hq hc
      have hd₁ := hd false
      have hd₂ := hd true
      cases b <;> cases c <;> simp only [if_pos ha,if_pos hc] <;> omega
    cases b <;> simp only [if_pos ha,if_neg hc] <;> omega
  by_cases hc : q
  · obtain ⟨c,hd⟩ := hq hc
    have hd₁ := hd false
    have hd₂ := hd true
    cases c <;> simp only [if_neg ha,if_pos hc] <;> omega
  simp only [if_neg ha,if_neg hc]
  omega

def gain (K M : Finset V) (u v : V) : ℕ :=
  if K.card = 3 then (if u ∈ M then 1 else 0) + (if v ∈ M then 1 else 0) else 0

theorem shared_bound {u v : V} (hu : Opposite U K u) (hv : Opposite W K v)
    (hk : K.card ≤ 3) (hm : M ⊆ K) (hg : Respects U W x y g)
    (he : ∀ b c, ∀ f : V → 𝔽, ∑ w ∈ M, f (g b c w) = 0) :
    2 * (∑ b, ∑ c, shared K (g b c)) + 4 * M.card + 3 * gain K M u v ≤ 8 * (K.card - 1) := by
  rcases marks_card hk hm (he false false (fun _ => 1)) with hz | ht
  · have hl (b c) : shared K (g b c) ≤ K.card - 1 := Nat.sub_le_sub_right card_image_le _
    have h₁ := hl true true
    have h₂ := hl true false
    have h₃ := hl false true
    have h₄ := hl false false
    simp only [Fintype.sum_bool]
    rw [card_eq_zero.mp hz]
    simp [gain]
    omega
  have he' (b c) := two_marks ht (he b c)
  have hl (b c) := shared_lt hm ht (he' b c)
  by_cases h3 : K.card = 3
  · have hh (b c) : shared K (g b c) ≤ 1 := by have := hl b c; omega
    have hs := four_pairs (fun b c => shared K (g b c)) hh (u ∈ M) (v ∈ M)
    obtain ⟨k,_,_,_,hK⟩ := hu.2 h3
    obtain ⟨l,_,_,_,hL⟩ := hv.2 h3
    have h₁ (h : u ∈ M) : ∃ b, ∀ c, shared K (g b c) = 0 :=
      ⟨x k, fun c => shared_zero hm ht (he' _ c) h hK ((hg _ c).1 k rfl)⟩
    have h₂ (h : v ∈ M) : ∃ c, ∀ b, shared K (g b c) = 0 :=
      ⟨y l, fun b => shared_zero hm ht (he' b _) h hL ((hg b _).2 l rfl)⟩
    have := hs h₁ h₂
    rw [gain, if_pos h3]
    omega
  have h₁ := hl true true
  have h₂ := hl true false
  have h₃ := hl false true
  have h₄ := hl false false
  simp only [Fintype.sum_bool,gain,if_neg h3]
  omega

end
end RailBridge.CapWord
