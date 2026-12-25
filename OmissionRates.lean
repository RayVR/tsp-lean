import ManyPairs.LiftEven
import ManyPairs.LocalLaw
import FourComplements

/-!
# An exact cut condition for arbitrary omissions

Split each vertex at the marked pair and add a link between the halves.
Give the omitted edges rate zero. Each other edge and each link has
rate two thirds. A cut with exactly one edge of positive rate is the
only obstruction. The graph of positive edges can be disconnected.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : V → Finset E}

omit [Fintype E] in
private theorem two_thirds_cut (A B : Finset E) (hc : (B \ A).card ≠ 1) :
    LocalParity 3 (fun e => if e ∈ A then 0 else 2) B := by
  intro d h
  let p (e : E) : ℕ := if e ∈ A then 0 else 2
  let c e := if d e then 3 - p e else p e
  have h₁ : (∑ e ∈ B, (d e).toNat) ≤ ∑ e ∈ B, c e := by
    refine sum_le_sum fun e _ => ?_
    cases hd : d e <;> by_cases ha : e ∈ A <;> simp [c,p,ha,hd]
  have h₂ : (∑ e ∈ B, p e) ≤ (∑ e ∈ B, c e) + ∑ e ∈ B, (d e).toNat := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    cases hd : d e <;> by_cases ha : e ∈ A <;> simp [c,p,ha,hd]
  have h₃ : 3 * (∑ e ∈ B, (d e).toNat) ≤ (∑ e ∈ B, c e) + ∑ e ∈ B, p e := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    cases hd : d e <;> by_cases ha : e ∈ A <;> simp [c,p,ha,hd]
  have hs : (∑ e ∈ B, p e) = (B \ A).card * 2 := by
    rw [show B \ A = B.filter (· ∉ A) by ext; simp,← smul_eq_mul,← sum_const,sum_filter]
    simp [p,ite_not]
  change 3 ≤ ∑ e ∈ B, c e
  rw [Nat.odd_iff] at h
  omega

/-- A set of omissions of any size is possible exactly when the remaining
graph with the links has no bridge. -/
theorem omission_rates_iff (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hm : ∀ v, M v ⊆ star g v ∧ (M v).card = 2) (D : Finset E) :
    (∀ U, (border (manySplit g id M) U \ D.image Sum.inl).card ≠ 1) ↔
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (3*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ a, (∑ i, if a ∈ X i then 1 else 0 : ℕ) = q * (if a ∈ D then 0 else 2)) ∧
      ∀ v, (∑ i, if Odd (X i ∩ M v).card then 1 else 0 : ℕ) = q * 2 := by
  let A : Finset (E ⊕ V) := D.image Sum.inl
  let p (e : E) : ℕ := if e ∈ D then 0 else 2
  let L := manySplit g id M
  constructor
  · intro hc
    refine split_cut_rates (p := p) (z := fun _ => 2) (v := id) hl (by decide : 0 < 3)
      (fun _ => by unfold p; split <;> decide) (fun _ => by norm_num) hm Function.injective_id ?_
    intro f _
    let U := univ.filter fun u => f u
    have hb : (univ.filter fun a => f (L a).1 ≠ f (L a).2) = border L U := by
      ext a
      cases h : f (L a).1 <;> cases k : f (L a).2 <;> simp [U,border,h,k]
    have hp : Sum.elim p (fun _ : V => (2:ℕ)) = fun e => if e ∈ A then 0 else 2 := by
      funext a
      cases a <;> simp [p,A]
    rw [hp,hb]
    exact two_thirds_cut A _ (hc U)
  rintro ⟨q,hq,X,hX,hf,hM⟩ U hU
  choose Y hY ha hb using fun i => manySplit_lift (v := id) hl hm Function.injective_id (hX i)
  have hn (i) : Y i ⊆ Aᶜ := by
    intro a h
    apply mem_compl.mpr
    intro he
    obtain ⟨e,hd,rfl⟩ := mem_image.mp he
    have hle := single_le_sum (s := univ) (f := fun j => if e ∈ X j then 1 else (0:ℕ))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    simp [hf,hd,(ha i e).mp h] at hle
  obtain ⟨a,he⟩ := card_eq_one.mp hU
  obtain ⟨i,hi⟩ : ∃ i, a ∈ Y i := by
    apply Classical.byContradiction
    intro hn'
    have hh := not_exists.mp hn'
    cases a with
    | inl a =>
      have hne : a ∉ D := by
        intro hd
        have h : Sum.inl a ∈ border L U \ A := by rw [he]; simp
        exact (mem_sdiff.mp h).2 (mem_image_of_mem Sum.inl hd)
      simp only [ha] at hh
      have hx := hf a
      simp [hh,hne,hq.ne'] at hx
    | inr v =>
      simp only [hb] at hh
      have hx := hM v
      simp [hh,hq.ne'] at hx
  have heq : Y i ∩ border L U = {a} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr
      (mem_inter.mpr ⟨hi,(mem_sdiff.mp (he.symm ▸ mem_singleton_self a)).1⟩))
    rw [← he]
    exact fun b h => mem_sdiff.mpr ⟨(mem_inter.mp h).2,mem_compl.mp (hn i (mem_inter.mp h).1)⟩
  have hx := even_inter_border (hY i) U
  rw [heq,card_singleton] at hx
  exact absurd hx (by decide)

#print axioms omission_rates_iff

end
end RailBridge.Paired
