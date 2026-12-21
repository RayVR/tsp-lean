import ArmChoice
import CapAlternation
import BridgeExchange

/-!
# Arm selection

One local change of edges keeps the graph connected.
Induction on `s` extends this result to all elements of `s`.
-/

namespace RailBridge.Uniform
open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

omit [Fintype V] in
/-- This theorem selects one edge set `Y i (σ i)` for each element `i ∈ s` and keeps the graph connected. -/
theorem arm_selection {I J : Type} [DecidableEq I] [Nonempty J]
    (s : Finset I) (X : Finset E) (o : I → V) (A : I → Finset E) (Y : I → J → Finset E)
    (hx : ∀ i ∈ s, X ∩ border g {o i} = ∅)
    (hd : ∀ i ∈ s, ∀ k ∈ s, i ≠ k →
      A k ∩ border g {o i} = ∅ ∧ ∀ j, Y k j ∩ border g {o i} = ∅)
    (hc : Connected g (X ∪ s.biUnion A))
    (hstep : ∀ i ∈ s, ∀ D : Finset E, D ∩ border g {o i} = ∅ →
      Connected g (D ∪ A i) → ∃ j, Connected g (D ∪ Y i j)) :
    ∃ σ : I → J, Connected g (X ∪ s.biUnion fun i => Y i (σ i)) := by
  induction s using Finset.induction generalizing X with
  | empty =>
    obtain ⟨j₀⟩ := ‹Nonempty J›
    refine ⟨fun _ => j₀, ?_⟩
    simpa using hc
  | @insert a s ha ih =>
    have hD : (X ∪ s.biUnion A) ∩ border g {o a} = ∅ := by
      rw [union_inter_distrib_right, hx a (mem_insert_self a s), empty_union,
        ← disjoint_iff_inter_eq_empty, disjoint_biUnion_left]
      intro k hk
      rw [disjoint_iff_inter_eq_empty]
      exact (hd a (mem_insert_self a s) k (mem_insert_of_mem hk) (fun h => ha (h ▸ hk))).1
    have hDa : Connected g ((X ∪ s.biUnion A) ∪ A a) := by
      have heq : (X ∪ s.biUnion A) ∪ A a = X ∪ (insert a s).biUnion A := by
        rw [biUnion_insert, union_assoc, union_comm (s.biUnion A) (A a)]
      rwa [heq]
    obtain ⟨j, hj⟩ := hstep a (mem_insert_self a s) (X ∪ s.biUnion A) hD hDa
    have hx' : ∀ i ∈ s, (X ∪ Y a j) ∩ border g {o i} = ∅ := by
      intro i hi
      rw [union_inter_distrib_right, hx i (mem_insert_of_mem hi), empty_union]
      exact (hd i (mem_insert_of_mem hi) a (mem_insert_self a s) (fun h => ha (h ▸ hi))).2 j
    have hd' : ∀ i ∈ s, ∀ k ∈ s, i ≠ k →
        A k ∩ border g {o i} = ∅ ∧ ∀ j', Y k j' ∩ border g {o i} = ∅ :=
      fun i hi k hk => hd i (mem_insert_of_mem hi) k (mem_insert_of_mem hk)
    have hc' : Connected g ((X ∪ Y a j) ∪ s.biUnion A) := by
      rwa [union_right_comm] at hj
    have hstep' : ∀ i ∈ s, ∀ D : Finset E, D ∩ border g {o i} = ∅ →
        Connected g (D ∪ A i) → ∃ j', Connected g (D ∪ Y i j') :=
      fun i hi => hstep i (mem_insert_of_mem hi)
    obtain ⟨σ, hσ⟩ := ih (X ∪ Y a j) hx' hd' hc' hstep'
    refine ⟨Function.update σ a j, ?_⟩
    have heq : X ∪ (insert a s).biUnion (fun i => Y i (Function.update σ a j i)) =
        (X ∪ Y a j) ∪ s.biUnion (fun i => Y i (σ i)) := by
      rw [biUnion_insert, Function.update_self, ← union_assoc]
      congr 1
      refine biUnion_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (by rintro rfl; exact ha hi)]
    rwa [heq]

#print axioms arm_selection

end RailBridge.Uniform

/-!
## Leg switch sets

Each index `j` gives a switch set `Y j` from `C` and the other sets `L k`.
Each item `a j` in `L j` that is not in `C` is in `Y i` for all `i ≠ j`.
Each item `e` in `L i` is in `Y i`, or it is in `Y j` for all `j ≠ i`.
-/

namespace RailBridge.Uniform
open Finset

private lemma mem_switch_of_not_mem {J E : Type} [Fintype J] [DecidableEq J] [DecidableEq E]
    (C : Finset E) (L : J → Finset E) {i j : J} {e : E}
    (he : e ∈ L i) (hC : e ∉ C) (hji : j ≠ i) :
    e ∈ (univ.biUnion L) ∩ symmDiff C ((univ.erase j).biUnion L) := by
  refine mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, he⟩, ?_⟩
  exact Finset.mem_symmDiff.mpr
    (Or.inr ⟨mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hji.symm, mem_univ i⟩, he⟩, hC⟩)

private lemma not_mem_erase_biUnion {J E : Type} [Fintype J] [DecidableEq J] [DecidableEq E]
    {L : J → Finset E} (hL : ∀ j k, j ≠ k → Disjoint (L j) (L k))
    {i : J} {e : E} (he : e ∈ L i) :
    e ∉ (univ.erase i).biUnion L := by
  simp only [mem_biUnion, mem_erase, mem_univ, and_true, not_exists, not_and]
  intro k hki hk
  exact disjoint_left.mp (hL k i hki) hk he

/-- Show that the switch sets `Y j` contain each `a j` and include each item of `L i`. -/
theorem leg_switch {J E : Type} [Fintype J] [DecidableEq J] [DecidableEq E]
    (C : Finset E) (L : J → Finset E) (a : J → E)
    (hL : ∀ j k, j ≠ k → Disjoint (L j) (L k))
    (ha : ∀ j, a j ∈ L j) (hc : ∀ j, a j ∉ C) :
    let Y := fun j => (univ.biUnion L) ∩ symmDiff C ((univ.erase j).biUnion L)
    (∀ i j, i ≠ j → a j ∈ Y i) ∧
    (∀ i e, e ∈ L i → e ≠ a i → e ∈ Y i ∨ ∀ j, j ≠ i → e ∈ Y j) := by
  refine ⟨fun i j hij => mem_switch_of_not_mem C L (ha j) (hc j) hij, fun i e he _ => ?_⟩
  exact if hC : e ∈ C then
    Or.inl (mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, he⟩,
      Finset.mem_symmDiff.mpr (Or.inl ⟨hC, not_mem_erase_biUnion hL he⟩)⟩)
  else
    Or.inr fun j hji => mem_switch_of_not_mem C L he hC hji

#print axioms leg_switch

end RailBridge.Uniform

/-!
## Color changes on each leg

The legs at different centers share no edge.
The global color change has the required effect on each local set.
-/

namespace RailBridge.Uniform
open Finset

private theorem mem_global_iff {I J E : Type} [Fintype I] [Fintype J]
    [DecidableEq J] [DecidableEq E]
    (L : I → J → Finset E)
    (hpack : ∀ i k, i ≠ k → Disjoint (univ.biUnion (L i)) (univ.biUnion (L k)))
    (σ : I → J) {i : I} {e : E} (he : e ∈ univ.biUnion (L i)) :
    e ∈ (univ.biUnion fun k => (univ.erase (σ k)).biUnion (L k)) ↔
      e ∈ (univ.erase (σ i)).biUnion (L i) := by
  constructor
  · intro hG
    obtain ⟨k, _, hk⟩ := mem_biUnion.mp hG
    obtain ⟨j, _, hej⟩ := mem_biUnion.mp hk
    have hik : i = k := by
      by_contra hne
      exact Finset.disjoint_left.mp (hpack i k hne) he
        (mem_biUnion.mpr ⟨j, mem_univ j, hej⟩)
    subst hik
    exact hk
  · intro hi
    exact mem_biUnion.mpr ⟨i, mem_univ i, hi⟩

/-- If `σ` agrees with `τ` on `s`, then `X` and the local sets on `s` stay in the global
symmetric difference. -/
theorem leg_transfer {I J E : Type} [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq E]
    (s : Finset I) (X C : Finset E) (L : I → J → Finset E)
    (hX : X ⊆ C) (hx : ∀ i, Disjoint X (univ.biUnion (L i)))
    (hpack : ∀ i k, i ≠ k → Disjoint (univ.biUnion (L i)) (univ.biUnion (L k)))
    (τ σ : I → J) (hs : ∀ i ∈ s, σ i = τ i) :
    (X ∪ s.biUnion (fun i => (univ.biUnion (L i)) ∩
      symmDiff C ((univ.erase (τ i)).biUnion (L i)))) ⊆
      symmDiff C (univ.biUnion fun i => (univ.erase (σ i)).biUnion (L i)) := by
  intro e he
  rcases mem_union.mp he with heX | heS
  · rw [Finset.mem_symmDiff]
    refine Or.inl ⟨hX heX, ?_⟩
    intro heG
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp heG
    obtain ⟨j, _, hej⟩ := mem_biUnion.mp hi
    exact Finset.disjoint_left.mp (hx i) heX (mem_biUnion.mpr ⟨j, mem_univ j, hej⟩)
  · obtain ⟨i, his, heI⟩ := mem_biUnion.mp heS
    obtain ⟨heL, heD⟩ := mem_inter.mp heI
    have hiff := mem_global_iff L hpack σ heL
    rw [hs i his] at hiff
    rw [Finset.mem_symmDiff] at heD ⊢
    simpa only [hiff] using heD

#print axioms leg_transfer

end RailBridge.Uniform

/-!
## Simultaneous choices for one color

The color must connect the graph through the centers in `s`.
For each such center, select one leg to leave unchanged.
These choices ensure connectivity for all choices at other centers.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}
variable {J : Type} [Fintype J] [DecidableEq J] [Nontrivial J]
variable {I : Type} [Fintype I] [DecidableEq I]


theorem color_legs (s : Finset I) (X C : Finset E) (o m : I → V) (a : I → J → E)
    (L : I → J → Finset E)
    (hXC : X ⊆ C) (hx : ∀ i, Disjoint X (univ.biUnion (L i)))
    (hxo : ∀ i ∈ s, X ∩ border g {o i} = ∅)
    (hA : ∀ i ∈ s, ∀ j, a i j ∉ C)
    (hroot : ∀ i j, L i j ∩ border g {o i} = {a i j})
    (hsep : ∀ i k, i ≠ k → (univ.biUnion (L k)) ∩ border g {o i} = ∅)
    (hp : ∀ i j, ∀ f : V → ZMod 2,
      (∑ e ∈ L i j, (f (g e).1 + f (g e).2)) = f (o i) + f (m i))
    (hd : ∀ i j k, j ≠ k → Disjoint (L i j) (L i k))
    (hpack : ∀ i k, i ≠ k → Disjoint (univ.biUnion (L i)) (univ.biUnion (L k)))
    (hc : Connected g (X ∪ s.biUnion fun i => univ.image (a i))) :
    ∃ τ : I → J, ∀ σ : I → J, (∀ i ∈ s, σ i = τ i) →
      Connected g (symmDiff C (univ.biUnion fun i => (univ.erase (σ i)).biUnion (L i))) := by
  let Y := fun i j => (univ.biUnion (L i)) ∩ symmDiff C ((univ.erase j).biUnion (L i))
  have ha (i j) : a i j ∈ L i j := by
    have ht : a i j ∈ L i j ∩ border g {o i} := by rw [hroot]; simp
    exact (mem_inter.mp ht).1
  have hn (i) (_ : i ∈ s) (k) (_ : k ∈ s) (hne : i ≠ k) :
      univ.image (a k) ∩ border g {o i} = ∅ ∧ ∀ j, Y k j ∩ border g {o i} = ∅ := by
    have ht (S : Finset E) (hS : S ⊆ univ.biUnion (L k)) : S ∩ border g {o i} = ∅ := by
      apply subset_empty.mp
      rw [← hsep i k hne]
      exact inter_subset_inter hS (Subset.refl _)
    refine ⟨ht _ ?_, fun _ => ht _ inter_subset_left⟩
    intro e he
    obtain ⟨j, _, rfl⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨j, mem_univ j, ha k j⟩
  obtain ⟨τ, ht⟩ := arm_selection s X o (fun i => univ.image (a i)) Y hxo hn hc
    (fun i hi D hfree hconn => by
      obtain ⟨ha', hu'⟩ := leg_switch C (L i) (a i) (hd i) (ha i) (hA i hi)
      obtain ⟨j, k, hjk⟩ := exists_pair_ne J
      exact arm_choice D (o i) (m i) (a i) (L i) (Y i) hfree hconn (hroot i) (hp i) ha'
        ⟨j, k, hjk, fun l _ => hu' l⟩)
  exact ⟨τ, fun σ h => connected_mono ht (leg_transfer s X C L hXC hx hpack τ σ h)⟩

#print axioms color_legs

end RailBridge.Uniform
