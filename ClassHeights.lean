import ClassJoins
import RepairFiltration

/-!
# A height test for the joint cost of parity joins

A binary label records a cut. A class of odd sum makes it an obstruction.
An edge removes all the labels with unequal values at its ends.
A law of even edge sets and the heights can depend on one chain of tests.
-/

namespace RailBridge.SharedJoins
open Finset Binary
noncomputable section
local notation "𝔽" => ZMod 2

open Height Classical

variable {V E K : Type} [Fintype V] [DecidableEq K]

/-- A binary label with odd sum on some class. -/
def Obstruction (L : V → K) :=
  {f : V → 𝔽 // ∃ i, (∑ v ∈ univ.filter (fun u => L u = i), f v) ≠ 0}

/-- An edge removes precisely the labels that distinguish its ends. -/
def removes (g : E → V × V) (L : V → K) (e : E) : Set (Obstruction L) :=
  {f | diff g f.val e ≠ 0}

/-- Obstructions that are constant on every component of the even set. -/
def leftOver (g : E → V × V) (L : V → K) (s : Finset E) : Set (Obstruction L) :=
  {f | ∀ e ∈ s, diff g f.val e = 0}

variable {g : E → V × V} {L : V → K} [DecidableEq E]

theorem covers_iff {s F : Finset E} :
    Covers (removes g L) (leftOver g L s) F ↔
      ∀ i f, (∀ e ∈ s ∪ F, diff g f e = 0) →
        (∑ v ∈ univ.filter (fun u => L u = i), f v) = 0 := by
  constructor
  · intro h i f hf
    by_contra hn
    obtain ⟨e,he,hne⟩ := h ⟨f,i,hn⟩ (fun e he => hf e (mem_union_left _ he))
    exact hne (hf e (mem_union_right _ he))
  intro h f hf
  obtain ⟨i,hi⟩ := f.property
  by_contra hn
  refine hi (h i f.val ?_)
  intro e he
  rcases mem_union.mp he with hs | he'
  · exact hf e hs
  · exact by_contra fun hne => hn ⟨e,he',hne⟩

variable [Fintype E] {B : E → ℝ}

/-- Split each edge budget between its initial use and twice its repair height. -/
def Accounts (g : E → V × V) (L : V → K) (B : E → ℝ)
    (Γ : Set (Set (Set (Obstruction L)))) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (s : I → Finset E) (b : E → ℝ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, EvenState g (s i)) ∧
    (∀ e, Use p s e + 2 * b e ≤ B e) ∧
    Certificate (removes g L) (fun i => leftOver g L (s i)) p b Γ

/-- All chains can use the same law and heights if the full test holds. -/
theorem Accounts.restrict (h : Accounts g L B Set.univ)
    (Γ : Set (Set (Set (Obstruction L)))) : Accounts g L B Γ := by
  obtain ⟨I,hI,p,s,b,hp,hu,hs,hb,hc⟩ := h
  exact ⟨I,hI,p,s,b,hp,hu,hs,hb,hc.restrict (Set.subset_univ _)⟩

private theorem full_cover
    (h : ∀ Γ, IsChain (· ⊆ ·) Γ → Accounts g L B Γ) :
    ∀ x, ∃ e, x ∈ removes g L e := by
  intro x
  by_contra hn
  have hx (e : E) : x ∉ removes g L e := fun he => hn ⟨e,he⟩
  let D : Set (Set (Obstruction L)) := {U | x ∈ U}
  have hd (e) : back (removes g L e) D = D := by
    ext U
    simp [back,D,hx]
  have hchain : IsChain (· ⊆ ·) {D} := by
    rintro _ ha _ hb hne
    exact (hne ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)).elim
  obtain ⟨I,hI,p,s,b,_,hu,_,_,H,_,_,hc⟩ := h {D} hchain
  have hs (i) : leftOver g L (s i) ∈ D := fun e _ => not_not.mp (hx e)
  have hh := hc D (Set.mem_singleton _) (fun _ _ hsub hmem => hsub hmem) (by simp [D])
  simp [mass,hs,hu,hd] at hh
  exact (not_le.mpr zero_lt_one) hh

variable [Fintype K]

/-- A price bound supplies one choice for all tests, even incomparable ones. -/
theorem accounts_of_prices
    (h : ∀ w : E → ℝ, (∀ e, 0 ≤ w e) → Within g L w (∑ e, B e * w e)) :
    Accounts g L B Set.univ := by
  let J := {a : Finset E × Finset E //
    EvenState g a.1 ∧ Covers (removes g L) (leftOver g L a.1) a.2}
  let s (j : J) := j.val.1
  let F (j : J) := j.val.2
  let cost (j : J) (e : E) : ℝ :=
    (if e ∈ s j then 1 else 0) + 2 * (if e ∈ F j then 1 else 0)
  have htest (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
      ∃ j : J, (∑ e, cost j e * w e) ≤ ∑ e, B e * w e := by
    obtain ⟨a,R,ha,hr,hprice⟩ := (h w hw).space
    refine ⟨⟨(a,R),ha,covers_iff.mpr hr⟩,?_⟩
    simpa only [cost,s,F,add_mul,mul_assoc,ite_mul,one_mul,zero_mul,sum_add_distrib,
      ← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter] using hprice
  obtain ⟨p,hp,hu,hb⟩ := load_distribution cost htest
  refine ⟨J,inferInstance,p,s,Use p F,hp,hu,fun j => j.property.1,?_,
    of_covers hp (fun j => j.property.2) (fun _ => le_rfl)⟩
  intro e
  simpa only [cost,Use,mul_add,mul_comm (p _) 2,mul_ite,mul_one,mul_zero,
    sum_add_distrib,mul_sum] using hb e

#print axioms accounts_of_prices

/-- A different law and a different system of heights on each chain suffice. -/
theorem prices_of_chains
    (h : ∀ Γ, IsChain (· ⊆ ·) Γ → Accounts g L B Γ)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    Within g L w (∑ e, B e * w e) := by
  obtain ⟨Γ,hΓ,hcost⟩ := chain_for_price (full_cover h) hw
  obtain ⟨I,hI,p,s,b,hp,hu,hs,hb,hd⟩ := h Γ hΓ
  obtain ⟨F,hF,hr⟩ := hcost _ p b hp hd
  let a (i : I) := (∑ e ∈ s i, w e) + 2 * ∑ e ∈ F i, w e
  let M := ∑ e, B e * w e
  have hh : ∑ i, p i * a i ≤ M := by
    calc
      _ = (∑ e, Use p s e * w e) + 2 * ∑ i, p i * ∑ e ∈ F i, w e := by
        rw [use_price,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun i _ => by unfold a; ring
      _ ≤ (∑ e, Use p s e * w e) + 2 * ∑ e, b e * w e := by linarith only [hr]
      _ ≤ M := by
        rw [mul_sum,← sum_add_distrib]
        refine sum_le_sum fun e _ => ?_
        rw [← mul_assoc,← add_mul]
        exact mul_le_mul_of_nonneg_right (hb e) (hw e)
  have hex : ∃ i, a i ≤ M := by
    by_contra! hn
    have hpos : ∃ i, 0 < p i := by
      by_contra! hz
      have he : ∑ i, p i ≤ 0 := sum_nonpos fun i _ => hz i
      linarith only [hu,he]
    obtain ⟨i,hi⟩ := hpos
    have ht : (∑ j, p j * M) < ∑ j, p j * a j :=
      sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hn j).le (hp j))
        ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hn i) hi⟩
    rw [← sum_mul,hu,one_mul] at ht
    exact (not_lt.mpr hh) ht
  obtain ⟨i,hi⟩ := hex
  exact within_of_space (hs i) (covers_iff.mp (hF i)) hw hi

theorem prices_iff_chains :
    (∀ w : E → ℝ, (∀ e, 0 ≤ w e) → Within g L w (∑ e, B e * w e)) ↔
    ∀ Γ, IsChain (· ⊆ ·) Γ → Accounts g L B Γ :=
  ⟨fun h Γ _ => (accounts_of_prices h).restrict Γ,prices_of_chains⟩

/-- The separate chain tests imply a single law and heights for all families of states. -/
theorem accounts_iff_chains :
    Accounts g L B Set.univ ↔ ∀ Γ, IsChain (· ⊆ ·) Γ → Accounts g L B Γ :=
  ⟨fun h Γ _ => h.restrict Γ,fun h => accounts_of_prices (prices_of_chains h)⟩

#print axioms prices_of_chains
#print axioms accounts_iff_chains

end
end RailBridge.SharedJoins
