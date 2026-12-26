import ReserveList

/-!
# Correlated rooted trees from one path

For each triple choose one of two crossing pairs. Change the
first initial root pair in half of the triples. Use all four
root edges in its join. The six initial pairs are then uniform.
-/

namespace CutParityLaw.Six

open Finset RailBridge PathPair
noncomputable section

private theorem initial_pairs (p : Pattern) (hp : p.1 < 3) :
    ∃ (f : Bool → Fin 4 → Bool) (b : Bool → Fin 3 → Fin 4 → Bool),
      (∀ s, (∑ j, bit (f s j)) = 0) ∧ (∀ s i, (∑ j, (b s i j).toNat) = 2) ∧
      (∀ j, (∑ s, ∑ i, (b s i j).toNat) = 3) ∧
      (∀ j l, j ≠ l → (∑ s, ∑ i, (b s i j).toNat * (b s i l).toNat) = 1) ∧
      ∀ j, (∑ s, ∑ i, (b s i j ^^ layout p (f s) false i j).toNat) = 1 := by
  obtain ⟨q,hq,_,ht,_⟩ := choose_pair p hp 0
  let f (s : Bool) (j : Fin 4) := parity q j ^^ (s && !parity p j)
  let b (s : Bool) (i : Fin 3) (j : Fin 4) :=
    if i = 0 then parity p j ^^ s else layout p (f s) false i j
  refine ⟨f,b,?_⟩
  unfold b f
  simp only [turn,Fin.sum_univ_four,Fintype.sum_bool,Fin.sum_univ_three] at ht ⊢
  decide +revert

variable {V E : Type} [Fintype V] [Fintype E] {g : E → V × V} {a : Fin 4 → V} {p : Pattern}

/-- A uniform finite list. The initial pair is uniform on all six choices.
Each edge belongs to half the initial sets and one sixth of the joins. -/
def RootedList (g : E → V × V) (a : Fin 4 → V) (M : E → ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ H J : (Fin k × Bool) × Fin 3 → E ⊕ Fin 4 → ℕ,
    (∀ x e, H x e ≤ 1 ∧ J x e ≤ 1) ∧
    (∀ e, (∑ x, H x e) = 3 * k ∧ (∑ x, J x e) = k) ∧
    (∀ x, Connected g (univ.filter fun e => 0 < H x (.inl e))) ∧
    (∀ x, (∑ e, H x (.inl e)) + 1 = Fintype.card V) ∧
    (∀ y e, H (y,0) (.inl e) = M e ∧ J (y,0) (.inl e) = 0) ∧
    (∀ x, (∑ j, H x (.inr j)) = 2) ∧
    (∀ i j, i ≠ j → (∑ x, H x (.inr i) * H x (.inr j)) = k) ∧
    ∀ x z, Even (crossing (close g a) (H x + J x) z)

/-- Select the internal sets before the parity requests. All costs are absent
from the resulting list. -/
theorem ready_trees {M : E → ℕ} (hp : p.1 < 3) (h : ∀ w, Ready g a p M w)
    (hn : Fintype.card E + 2 = 2 * Fintype.card V) : RootedList g a M := by
  classical
  obtain ⟨k,hk,H,R,hH,hfix,hs⟩ := uniform_reserve h
  obtain ⟨f,b,hf,h₂,h₃,hpair,h₁⟩ := initial_pairs p hp
  choose r J hr hzero hJ he using fun y => (hH y).repair (f y.2) (hf _)
  let T (x : (Fin k × Bool) × Fin 3) :=
    Sum.elim (H x.1 x.2) (fun j => (b x.1.2 x.2 j).toNat)
  let D (x : (Fin k × Bool) × Fin 3) :=
    Sum.elim (J x.1 x.2) (fun j => (b x.1.2 x.2 j ^^ parity (r x.1 x.2) j).toNat)
  have ht (e) : (∑ x : (Fin k × Bool) × Fin 3, H x.1 x.2 e) = 3 * k := by
    rw [Fintype.sum_prod_type]
    have hu := sum_congr (show (univ : Finset (Fin k × Bool)) = univ from rfl) (fun y _ => (hH y).loads e)
    rw [sum_add_distrib,hs] at hu
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,smul_eq_mul] at hu
    change (∑ y, ∑ i, H y i e) = 3 * k
    linarith only [hu]
  have hc (x : (Fin k × Bool) × Fin 3) := (hH x.1).connected x.2
  refine ⟨k,hk,T,D,?_,?_,hc,tree_size (I := (Fin k × Bool) × Fin 3) (H := fun x => H x.1 x.2) hn (m := 3*k)
    (by simp; ring) ht hc,
    fun y e => ⟨congrFun (hfix y) e,congrFun (hzero y) e⟩,fun x => h₂ _ _,?_,fun x => toggle (he x.1 x.2) (b x.1.2 x.2)⟩
  · rintro x (e|j)
    · exact ⟨(hH _).simple _ _,(single_le_sum (f := fun i => J x.1 i e) (fun i _ => Nat.zero_le _)
        (mem_univ x.2)).trans ((hJ x.1 e).trans_le ((hH _).bound e))⟩
    have hb : ∀ c : Bool, c.toNat ≤ 1 := by decide
    exact ⟨hb _,hb _⟩
  · rintro (e|j)
    · refine ⟨ht e,?_⟩
      change (∑ x : (Fin k × Bool) × Fin 3, J x.1 x.2 e) = k
      rw [Fintype.sum_prod_type]
      simp_rw [hJ]
      exact hs _
    simp only [T,D,Sum.elim_inr,Fintype.sum_prod_type,hr,h₁,h₃,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one,mul_comm,and_self]
  intro i j hij
  simp only [T,Sum.elim_inr,Fintype.sum_prod_type,hpair i j hij,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one]

/-- One path suffices when its complement meets all cuts of size four or six. -/
theorem LeavesTwo.rooted_list [DecidableEq V] [DecidableEq E] {L : Finset E}
    (hc : LeavesTwo g a L p 8) (hr : RegularShore g a) (hp : p.1 < 3)
    (hL : Fills g a p (fun e => (decide (e ∈ L)).toNat)) :
    RootedList g a (fun e => (decide (e ∈ L)).toNat) := by
  have h := hr.close_properties.2.1 (fun _ => 1)
  simp only [sum_const,card_univ,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,
    smul_eq_mul,mul_one] at h
  exact ready_trees hp (fun w => (hc.priced (path_connected hL) hr hp w).first_row hL) (by omega)

#print axioms ready_trees
#print axioms LeavesTwo.rooted_list

end
end CutParityLaw.Six
