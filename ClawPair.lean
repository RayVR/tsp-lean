import DisjointLegs
import ThreePaths
import FreeCorrection

/-!
# Initial colors at the stars

Each star in `s` puts its three arms in the complement of `Y`.
Each star in `sᶜ` puts its three arms in `Y`.
Then `free_correction` adds edges not in `X`, `B`, or the star arms to make an even edge set.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The even set contains `X` and the arms of `sᶜ`. Its complement contains `B` and the arms of `s`. -/
theorem claw_base (s : Finset I) (X B : Finset E) (a : I → Fin 3 → E) (D : I → Finset E)
    (hB : Disjoint X B)
    (hX : ∀ i, Disjoint X (univ.image (a i) ∪ D i))
    (hY : ∀ i, Disjoint B (univ.image (a i) ∪ D i))
    (hdis : ∀ i k, i ≠ k →
      Disjoint (univ.image (a i) ∪ D i) (univ.image (a k) ∪ D k))
    (hpar : ∀ U : Finset V, (X ∪ B ∪ univ.biUnion (fun i => univ.image (a i)))ᶜ ∩ border g U = ∅ →
      Even ((X ∪ sᶜ.biUnion (fun i => univ.image (a i))) ∩ border g U).card) :
    ∃ Y : Finset E, EvenState g Y ∧ X ⊆ Y ∧ B ⊆ Yᶜ ∧
      (∀ i ∈ s, ∀ j, a i j ∉ Y) ∧ (∀ i ∈ sᶜ, ∀ j, a i j ∉ Yᶜ) := by
  let A : Finset E := univ.biUnion (fun i => univ.image (a i))
  let R : Finset E := X ∪ sᶜ.biUnion (fun i => univ.image (a i))
  let T : Finset E := (X ∪ B ∪ A)ᶜ
  have hd : Disjoint R T := by
    rw [disjoint_left]
    intro e heR heT
    rw [mem_compl] at heT
    apply heT
    rcases mem_union.mp heR with heX | heS
    · exact mem_union_left _ (mem_union_left _ heX)
    · rcases mem_biUnion.mp heS with ⟨i, _, hei⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, hei⟩)
  obtain ⟨Y, hRY, hYRT, hYe⟩ := free_correction R T hd hpar
  refine ⟨Y, hYe, subset_union_left.trans hRY, ?_, ?_, ?_⟩
  · intro e heB
    rw [mem_compl]
    intro heY
    rcases mem_union.mp (hYRT heY) with heR | heT
    · rcases mem_union.mp heR with heX | heS
      · exact disjoint_left.mp hB heX heB
      · rcases mem_biUnion.mp heS with ⟨i, _, hei⟩
        exact disjoint_left.mp (hY i) heB (mem_union_left _ hei)
    · exact (mem_compl.mp heT) (mem_union_left _ (mem_union_right _ heB))
  · intro i hi j hijY
    have hai : a i j ∈ univ.image (a i) := mem_image_of_mem (a i) (mem_univ j)
    rcases mem_union.mp (hYRT hijY) with heR | heT
    · rcases mem_union.mp heR with heX | heS
      · exact disjoint_left.mp (hX i) heX (mem_union_left _ hai)
      · rcases mem_biUnion.mp heS with ⟨k, hk, hak⟩
        have hik : i ≠ k := fun h => by subst h; exact (mem_compl.mp hk) hi
        exact disjoint_left.mp (hdis i k hik) (mem_union_left _ hai) (mem_union_left _ hak)
    · exact (mem_compl.mp heT) (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, hai⟩))
  · intro i hi j
    rw [mem_compl, not_not]
    exact hRY (mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_image_of_mem (a i) (mem_univ j)⟩))

#print axioms claw_base

end RailBridge.Uniform

/-!
## Edges at different centers

Each center `o k` has three arm edges `a k j` to vertices `x k j`, and a local edge set `D k`.
No vertex `x k j` is equal to a center `o i`.
No edge in `D k` is in `border g {o i}`.
Each union `univ.biUnion (L k)` is a subset of `univ.image (a k) ∪ D k`.
Then for `i ≠ k`, the intersection of `univ.biUnion (L k)` and `border g {o i}` is empty.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype V] [Fintype I] [DecidableEq I] in
/-- Show that for `i ≠ k`, the intersection of `univ.biUnion (L k)` and `border g {o i}` is empty. -/
theorem arm_non_touch (o : I → V) (a : I → Fin 3 → E) (x : I → Fin 3 → V)
    (D : I → Finset E) (L : I → Fin 3 → Finset E)
    (ho : Function.Injective o)
    (hg : ∀ i j, g (a i j) = (o i, x i j) ∨ g (a i j) = (x i j, o i))
    (hn : ∀ i j k, x i j ≠ o k)
    (hd : ∀ i k, D i ∩ border g {o k} = ∅)
    (hl : ∀ i, univ.biUnion (L i) ⊆ univ.image (a i) ∪ D i) :
    ∀ i k, i ≠ k → (univ.biUnion (L k)) ∩ border g {o i} = ∅ := by
  intro i k hik
  ext e
  simp only [mem_inter, not_mem_empty, iff_false, not_and]
  intro he hb
  rcases mem_union.mp (hl k he) with ha | hD
  · rcases mem_image.mp ha with ⟨j, -, rfl⟩
    rw [mem_border] at hb
    have hki : o k ≠ o i := fun h => hik (ho h.symm)
    rcases hg k j with h | h <;> simp [h, hki, hn k j i] at hb
  · have hmem : e ∈ D k ∩ border g {o i} := mem_inter.mpr ⟨hD, hb⟩
    simp [hd k i] at hmem

#print axioms arm_non_touch

end RailBridge.Uniform

/-!
## Changes at sets of three edges

The two initial supports need only be connected.
After all three edges change color, the free edges must suffice for a parity correction.
Disjoint sets of free edges connect the three outer vertices of each star.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Change the color of one edge at each star. Correct parity and keep each color connected. -/
theorem claw_pair (he : EvenState g univ)
    (s : Finset I) (X B : Finset E) (o : I → V)
    (a : I → Fin 3 → E) (x : I → Fin 3 → V) (D : I → Finset E)
    (ho : Function.Injective o)
    (ha : ∀ i, Function.Injective (a i))
    (hg : ∀ i j, g (a i j) = (o i, x i j) ∨ g (a i j) = (x i j, o i))
    (hn : ∀ i j k, x i j ≠ o k)
    (hd : ∀ i k, D i ∩ border g {o k} = ∅)
    (hc : ∀ i, ∀ f : V → Bool, (∀ e ∈ D i, f (g e).1 = f (g e).2) →
      ∀ j k, f (x i j) = f (x i k))
    (hB : Disjoint X B)
    (hX : ∀ i, Disjoint X (univ.image (a i) ∪ D i))
    (hY : ∀ i, Disjoint B (univ.image (a i) ∪ D i))
    (hdis : ∀ i k, i ≠ k →
      Disjoint (univ.image (a i) ∪ D i) (univ.image (a k) ∪ D k))
    (hxo : ∀ i ∈ s, X ∩ border g {o i} = ∅)
    (hbo : ∀ i ∈ sᶜ, B ∩ border g {o i} = ∅)
    (hr : Connected g (X ∪ s.biUnion fun i => univ.image (a i)))
    (hb : Connected g (B ∪ sᶜ.biUnion fun i => univ.image (a i)))
    (hpar : ∀ U : Finset V, (X ∪ B ∪ univ.biUnion (fun i => univ.image (a i)))ᶜ ∩ border g U = ∅ →
      Even ((X ∪ sᶜ.biUnion (fun i => univ.image (a i))) ∩ border g U).card) :
    ∃ Z, Connected g Z ∧ EvenState g Z ∧ Connected g Zᶜ ∧ EvenState g Zᶜ := by
  obtain ⟨Y, hy, hx, hz, har, hab⟩ := claw_base s X B a D hB hX hY hdis hpar
  choose m L hL hroot hleg hp using fun i =>
    arm_paths (o i) (a i) (x i) (D i) (ha i) (hg i) (fun j => hn i j i) (hd i i) (hc i)
  have hsep := arm_non_touch o a x D L ho hg hn hd hL
  exact disjoint_legs s X B Y o m a L he hy (by decide) hx hz
    (fun i => (hX i).mono_right (hL i)) (fun i => (hY i).mono_right (hL i))
    hxo hbo har hab hroot hsep hp hleg
    (fun i k h => (hdis i k h).mono (hL i) (hL k)) hr hb

#print axioms claw_pair

end RailBridge.Uniform
