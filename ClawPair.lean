import PriorityLegs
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
theorem claw_base (s : Finset I) (X B : Finset E) (a : I → Fin 3 → E)
    (hB : Disjoint X B)
    (hX : ∀ i, Disjoint X (univ.image (a i)))
    (hY : ∀ i, Disjoint B (univ.image (a i)))
    (hdis : ∀ i k, i ≠ k → Disjoint (univ.image (a i)) (univ.image (a k)))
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
        exact disjoint_left.mp (hY i) heB hei
    · exact (mem_compl.mp heT) (mem_union_left _ (mem_union_right _ heB))
  · intro i hi j hijY
    have hai : a i j ∈ univ.image (a i) := mem_image_of_mem (a i) (mem_univ j)
    rcases mem_union.mp (hYRT hijY) with heR | heT
    · rcases mem_union.mp heR with heX | heS
      · exact disjoint_left.mp (hX i) heX hai
      · rcases mem_biUnion.mp heS with ⟨k, hk, hak⟩
        have hik : i ≠ k := fun h => by subst h; exact (mem_compl.mp hk) hi
        exact disjoint_left.mp (hdis i k hik) hai hak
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
The local sets of free edges can have common edges.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype V] [Fintype I] [DecidableEq I] in
/-- No edge of the star or its free set crosses a cut at a different center. -/
theorem arm_non_touch (o : I → V) (a : I → Fin 3 → E) (x : I → Fin 3 → V)
    (D : I → Finset E)
    (ho : Function.Injective o)
    (hg : ∀ i j, g (a i j) = (o i, x i j) ∨ g (a i j) = (x i j, o i))
    (hn : ∀ i j k, x i j ≠ o k)
    (hd : ∀ i k, D i ∩ border g {o k} = ∅) :
    ∀ i k, i ≠ k → (univ.image (a k) ∪ D k) ∩ border g {o i} = ∅ := by
  intro i k hik
  ext e
  simp only [mem_inter, not_mem_empty, iff_false, not_and]
  intro he hb
  rcases mem_union.mp he with ha | hD
  · rcases mem_image.mp ha with ⟨j, -, rfl⟩
    rw [mem_border] at hb
    have hki : o k ≠ o i := fun h => hik (ho h.symm)
    rcases hg k j with h | h <;> simp [h, hki, hn k j i] at hb
  · have hmem : e ∈ D k ∩ border g {o i} := mem_inter.mpr ⟨hD, hb⟩
    simp [hd k i] at hmem

#print axioms arm_non_touch

omit [Fintype V] [Fintype I] [DecidableEq I] in
/-- The arms and selected free edges can keep their colors in subsequent steps. -/
theorem protect_arm (o : I → V) (a : I → Fin 3 → E) (x : I → Fin 3 → V)
    (P D : I → Finset E)
    (ho : Function.Injective o)
    (hg : ∀ i j, g (a i j) = (o i, x i j) ∨ g (a i j) = (x i j, o i))
    (hn : ∀ i j k, x i j ≠ o k)
    (hP : ∀ i, P i ⊆ D i)
    (hd : ∀ i k, D i ∩ border g {o k} = ∅) :
    (∀ i k, i ≠ k → Disjoint (univ.image (a i)) (univ.image (a k) ∪ D k)) ∧
    (∀ i k, i ≠ k → Disjoint (P i) (D k) →
      Disjoint (univ.image (a i) ∪ P i) (univ.image (a k) ∪ D k)) := by
  have h1 : ∀ i k, i ≠ k → Disjoint (univ.image (a i)) (univ.image (a k) ∪ D k) := by
    have hnt := arm_non_touch o a x D ho hg hn hd
    intro i k hik
    rw [disjoint_left]
    intro e hei hek
    rcases mem_image.mp hei with ⟨j, -, rfl⟩
    have hmem : a i j ∈ (univ.image (a k) ∪ D k) ∩ border g {o i} := by
      refine mem_inter.mpr ⟨hek, ?_⟩
      rw [mem_border]
      rcases hg i j with h | h <;> simp [h, hn i j i]
    simp [hnt i k hik] at hmem
  refine ⟨h1, fun i k hik hPD => disjoint_union_left.mpr ⟨h1 i k hik, disjoint_union_right.mpr ?_⟩⟩
  exact ⟨((h1 k i hik.symm).mono_right subset_union_right).symm.mono_left (hP i), hPD⟩

#print axioms protect_arm

end RailBridge.Uniform

/-!
## Stars with common free edges

At each star the first two outer vertices have a connection in `Q i`.
The third vertex has a connection to them in `D i`.
Each nonempty subset must contain a possible first star `i`.
Its set `Q i` has no edge of `D k` for the other indices `k` in the subset.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}
variable {I : Type} [Fintype I] [DecidableEq I]

theorem claw_pair (he : EvenState g univ)
    (s : Finset I) (X B : Finset E) (o : I → V)
    (a : I → Fin 3 → E) (x : I → Fin 3 → V) (D Q : I → Finset E)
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
    (hQ : ∀ i, Q i ⊆ D i)
    (h01 : ∀ i, ∀ f : V → Bool, (∀ e ∈ Q i, f (g e).1 = f (g e).2) → f (x i 0) = f (x i 1))
    (hnxt : ∀ t : Finset I, t.Nonempty → ∃ i ∈ t, ∀ k ∈ t, k ≠ i → Disjoint (Q i) (D k))
    (hxo : ∀ i ∈ s, X ∩ border g {o i} = ∅)
    (hbo : ∀ i ∈ sᶜ, B ∩ border g {o i} = ∅)
    (hr : Connected g (X ∪ s.biUnion fun i => univ.image (a i)))
    (hb : Connected g (B ∪ sᶜ.biUnion fun i => univ.image (a i)))
    (hpar : ∀ U : Finset V, (X ∪ B ∪ univ.biUnion (fun i => univ.image (a i)))ᶜ ∩ border g U = ∅ →
      Even ((X ∪ sᶜ.biUnion (fun i => univ.image (a i))) ∩ border g U).card) :
    ∃ Z, Connected g Z ∧ EvenState g Z ∧ Connected g Zᶜ ∧ EvenState g Zᶜ := by
  obtain ⟨hdA, hprot⟩ := protect_arm o a x Q D ho hg hn hQ hd
  obtain ⟨Y, hy, hx, hz, har, hab⟩ := claw_base s X B a hB
    (fun i => (hX i).mono_right subset_union_left)
    (fun i => (hY i).mono_right subset_union_left)
    (fun i k h => (hdA i k h).mono_right subset_union_left) hpar
  choose m L hL hQ' hroot hleg hp using fun i =>
    arm_paths (o i) (a i) (x i) (D i) (Q i) (hQ i) (h01 i) (ha i) (hg i)
      (fun j => hn i j i) (hd i i) (hc i)
  have hsep (i k) (hik : i ≠ k) : univ.biUnion (L k) ∩ border g {o i} = ∅ :=
    disjoint_iff_inter_eq_empty.mp
      ((disjoint_iff_inter_eq_empty.mpr (arm_non_touch o a x D ho hg hn hd i k hik)).mono_left (hL k))
  let W := fun i => (univ.image (a i) ∪ Q i) ∩ univ.biUnion (L i)
  refine priority_legs s X B Y o m a L W he hy hx hz
    (fun i => (hX i).mono_right (hL i)) (fun i => (hY i).mono_right (hL i))
    hxo hbo har hab hroot hsep hp hleg ?_ ?_ (fun _ => inter_subset_right) ?_ hr hb
  · intro i e he
    refine mem_inter.mpr ⟨mem_union_left _ he, ?_⟩
    obtain ⟨j, _, rfl⟩ := mem_image.mp he
    have hj : a i j ∈ L i j ∩ border g {o i} := by rw [hroot]; simp
    exact mem_biUnion.mpr ⟨j, mem_univ j, (mem_inter.mp hj).1⟩
  · intro i j hj e he
    exact mem_inter.mpr ⟨hQ' i j hj he, mem_biUnion.mpr ⟨j, mem_univ j, he⟩⟩
  · intro t ht
    obtain ⟨i, hi, hdis⟩ := hnxt t ht
    exact ⟨i, hi, fun k hk hki =>
      (hprot i k hki.symm (hdis k hk hki)).mono inter_subset_left (hL k)⟩

#print axioms claw_pair

end RailBridge.Uniform
