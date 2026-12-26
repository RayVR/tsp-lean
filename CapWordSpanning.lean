import CapWordRanks

/-!
# Two words when one visits all the labels

For fixed changes, sum the four deficits. The second word can miss
one label. A change at that label limits its contribution.
-/

namespace RailBridge.CapWord

open Finset Module

noncomputable section

local notation "𝔽" => ZMod 2

variable {V I J : Type} [Fintype V] [DecidableEq V]
    {U : Word I V} {W : Word J V} {x : I → Bool} {y : J → Bool}

/-- The four partitions are constant on the two chosen sets of sides. -/
def Respects (U : Word I V) (W : Word J V) (x : I → Bool) (y : J → Bool)
    (g : Bool → Bool → V → V) : Prop :=
  ∀ b c, (∀ i, x i = b → g b c (U.pos i) = g b c (U.pos (U.next i))) ∧
    (∀ j, y j = c → g b c (W.pos j) = g b c (W.pos (W.next j)))

def deficit (f : V → V) : ℕ := (univ.image f).card - 1

/-- Only the label at i can be missing from the other word.
The two adjacent labels must occur there. -/
def Access (U : Word I V) (W : Word J V) (i : I) : Prop :=
  (∀ v, v ≠ U.pos i → ∃ j, W.pos j = v) ∧
    (∃ j, W.pos j = U.pos (U.next i)) ∧
    ∃ j, W.pos j = U.pos (U.next.symm i)

def miss (U : Word I V) (x : I → Bool) (i : I) (b : Bool) : ℕ :=
  if x i = b ∨ x (U.next.symm i) = b then 0 else 1

omit [Fintype V] [DecidableEq V] in
theorem misses (U : Word I V) (x : I → Bool) (i : I) :
    miss U x i false + miss U x i true + (if Change U x i then 1 else 0) = 1 := by
  rcases Bool.eq_false_or_eq_true (x i) with hi | hi <;>
    rcases Bool.eq_false_or_eq_true (x (U.next.symm i)) with hj | hj <;>
    simp [miss,Change,hi,hj]

omit [DecidableEq V] in
private theorem both_colors (hU : Function.Surjective U.pos) (o : V) (x : I → Bool) :
    finrank 𝔽 ↥(space U x false ⊓ space U x true) ≤ 1 := by
  rw [← card_singleton o]
  apply dimension_le
  intro p hp hp₀
  have ho := hp₀ o (mem_singleton_self o)
  funext v
  obtain ⟨i, rfl⟩ := hU v
  obtain ⟨j, rfl⟩ := hU o
  exact (agree U x p hp i j).trans ho

private theorem joint (x : I → Bool) (y : J → Bool) {i : I} (hi : Access U W i)
    (b : Bool) :
    finrank 𝔽 ↥((space U x b ⊓ space W y false) ⊓ (space U x b ⊓ space W y true))
      ≤ 1 + miss U x i b := by
  obtain ⟨j,hj⟩ := hi.2.1
  let o := W.pos j
  let K : Finset V := if x i = b ∨ x (U.next.symm i) = b then {o} else {U.pos i, o}
  have hc : K.card ≤ 1 + miss U x i b := by
    unfold K miss
    split
    · simp
    · exact (card_insert_le _ _).trans (by simp)
  refine (dimension_le (K := K) ?_).trans hc
  intro p hp h
  have ho := h o (by unfold K; split <;> simp)
  have he (k : J) : p (W.pos k) = 0 := (agree W y p ⟨hp.1.2,hp.2.2⟩ k j).trans ho
  funext v
  change p v = 0
  by_cases hv : v = U.pos i
  · rw [hv]
    by_cases hm : x i = b ∨ x (U.next.symm i) = b
    · rcases hm with hm | hm
      · rw [hp.1.1 i hm, ← hj, he j]
      obtain ⟨k,hk⟩ := hi.2.2
      have ha := hp.1.1 (U.next.symm i) hm
      rw [Equiv.apply_symm_apply, ← hk, he k] at ha
      exact ha.symm
    exact h _ (by simp [K, hm])
  obtain ⟨k,rfl⟩ := hi.1 v hv
  exact he k

private theorem one_bit [Nonempty V] [Fintype J] {g : Bool → Bool → V → V}
    (hg : Respects U W x y g) {i : I} (hi : Access U W i) (b : Bool) :
    deficit (g b false) + deficit (g b true) + 1 ≤ finrank 𝔽 ↥(space U x b) +
      (if Function.Surjective W.pos then 0 else miss U x i b) := by
  let A := space U x b
  let B := fun c => A ⊓ space W y c
  have hd (c : Bool) : deficit (g b c) + 1 ≤ finrank 𝔽 ↥(B c) := by
    have hp : 0 < (univ.image (g b c)).card := card_pos.mpr (univ_nonempty.image _)
    unfold deficit
    rw [Nat.sub_add_cancel hp]
    refine image_le (g b c) (fun f => ⟨?_,?_⟩)
    · intro k hk
      exact congrArg f ((hg b c).1 k hk)
    intro k hk
    exact congrArg f ((hg b c).2 k hk)
  have he := Submodule.finrank_sup_add_finrank_inf_eq (B false) (B true)
  have hm : finrank 𝔽 ↥(B false ⊔ B true) ≤ finrank 𝔽 A :=
    Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
  have hj : finrank 𝔽 ↥(B false ⊓ B true) ≤
      1 + (if Function.Surjective W.pos then 0 else miss U x i b) := by
    split
    · exact (Submodule.finrank_mono (show B false ⊓ B true ≤ space W y false ⊓ space W y true
        from inf_le_inf inf_le_right inf_le_right)).trans (both_colors ‹_› (U.pos i) y)
    exact joint x y hi b
  have h₀ := hd false
  have h₁ := hd true
  change _ ≤ finrank 𝔽 A + _
  omega

variable [Fintype I]

omit [DecidableEq V] in
private theorem two_colors (U : Word I V) (x : I → Bool) (a : ℕ) (ha : a ≤ 1)
    (hx : a = 1 → ∃ p, boundary U x p ≠ 0) :
    finrank 𝔽 ↥(space U x false ⊔ space U x true) + a ≤ Fintype.card V := by
  rw [← finrank_pi 𝔽]
  by_cases h : a = 1
  · rw [h]
    apply Submodule.finrank_lt
    intro he
    obtain ⟨p,hp⟩ := hx h
    have hm : p ∈ space U x false ⊔ space U x true := by rw [he]; trivial
    obtain ⟨q,hq,r,hr,rfl⟩ := Submodule.mem_sup.mp hm
    exact hp (by rw [boundary_add, boundary_eq_zero U x hq, boundary_eq_zero U x hr, zero_add])
  rw [show a = 0 by omega, Nat.add_zero]
  exact Submodule.finrank_le _

/-- A bound for the sum of the four component deficits.
One gain comes from a boundary equation. The other comes from access to the second word. -/
theorem spanning [Fintype J] {g : Bool → Bool → V → V} (hg : Respects U W x y g)
    (hU : Function.Surjective U.pos) {i : I} (hi : Access U W i)
    {a : ℕ} (ha : a ≤ 1) (hx : a = 1 → ∃ p, boundary U x p ≠ 0) :
    (∑ b, ∑ c, deficit (g b c)) + a +
      (if Function.Surjective W.pos ∨ Change U x i then 1 else 0) ≤ Fintype.card V := by
  letI : Nonempty V := ⟨U.pos i⟩
  have h₀ := one_bit hg hi false
  have h₁ := one_bit hg hi true
  have hc := both_colors hU (U.pos i) x
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (space U x false) (space U x true)
  have he := two_colors U x a ha hx
  have hm := misses U x i
  simp only [Fintype.sum_bool]
  by_cases hW : Function.Surjective W.pos <;> simp only [hW,true_or,false_or,if_true,if_false] at h₀ h₁ ⊢ <;> omega

#print axioms spanning

end
end RailBridge.CapWord
