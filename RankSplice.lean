import FirstPairs

namespace RailBridge

open Finset

variable {V U α : Type} [Fintype U] [DecidableEq α]

/-- Replace all labels that occur on the specified vertices by one label. -/
def fuseLabels (j : U → V) (a : V → α) (v : V) : Option α :=
  if a v ∈ univ.image (a ∘ j) then none else some (a v)

theorem fuseLabels_same (j : U → V) (a : V → α) (u : U) : fuseLabels j a (j u) = none :=
  if_pos (mem_image_of_mem (a ∘ j) (mem_univ u))

theorem fuseLabels_coarse (j : U → V) {a f : V → α}
    (hf : ∀ x y, a x = a y → f x = f y) (x y : V)
    (hxy : fuseLabels j a x = fuseLabels j a y) : fuseLabels j f x = fuseLabels j f y := by
  have hsub (v : V) (hv : a v ∈ univ.image (a ∘ j)) : f v ∈ univ.image (f ∘ j) := by
    obtain ⟨u, hu, he⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨u, hu, hf _ _ he⟩
  unfold fuseLabels at hxy ⊢
  split_ifs at hxy with hx hy hy
  · simp [hsub x hx, hsub y hy]
  · rw [hf x y (Option.some.inj hxy)]

end RailBridge

/-!
# Label number after `fuseLabels`

The image of `fuseLabels j a ∘ l` adds `none` to the remaining labels of `a`.
This result divides the label number of `a` minus `1` into two parts.
-/

namespace RailBridge
open Finset

variable {V U W α : Type} [Fintype U] [Fintype W] [Fintype V] [DecidableEq α]

private theorem fuseLabels_image (j : U → V) (l : W → V)
    (cover : ∀ v, (∃ u, j u = v) ∨ ∃ w, l w = v) (hit : ∃ u w, j u = l w) (a : V → α) :
    univ.image (fuseLabels j a ∘ l) =
      insert none (((univ.image a) \ (univ.image (a ∘ j))).image some) := by
  ext x
  constructor
  · intro hx
    obtain ⟨w, -, rfl⟩ := mem_image.mp hx
    simp only [Function.comp_apply, fuseLabels]
    split_ifs with hw
    · exact mem_insert_self none _
    · exact mem_insert_of_mem (mem_image_of_mem some
        (mem_sdiff.mpr ⟨mem_image_of_mem a (mem_univ (l w)), hw⟩))
  · intro hx
    rcases mem_insert.mp hx with rfl | hx
    · obtain ⟨u, w, h⟩ := hit
      exact mem_image.mpr ⟨w, mem_univ w, by simp [← h, fuseLabels_same]⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hyA, hyJ⟩ := mem_sdiff.mp hy
      obtain ⟨v, -, rfl⟩ := mem_image.mp hyA
      rcases cover v with ⟨u, rfl⟩ | ⟨w, rfl⟩
      · exact False.elim (hyJ (mem_image_of_mem (a ∘ j) (mem_univ u)))
      · exact mem_image.mpr ⟨w, mem_univ w, by simp [fuseLabels, hyJ]⟩

/-- The label number of `a` minus `1` is equal to the sum of the two parts for `j` and `l`. -/
theorem fuseLabels_rank (j : U → V) (l : W → V)
    (cover : ∀ v, (∃ u, j u = v) ∨ ∃ w, l w = v) (hit : ∃ u w, j u = l w) (a : V → α) :
    (((univ.image a).card - 1 : ℕ) : ℝ) =
      (((univ.image (a ∘ j)).card - 1 : ℕ) : ℝ) +
      (((univ.image (fuseLabels j a ∘ l)).card - 1 : ℕ) : ℝ) := by
  have hsub : univ.image (a ∘ j) ⊆ univ.image a := by
    intro y hy
    obtain ⟨u, -, rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem a (mem_univ (j u))
  have hpos : 0 < (univ.image (a ∘ j)).card := by
    obtain ⟨u, -, -⟩ := hit
    exact card_pos.mpr ⟨a (j u), mem_image_of_mem (a ∘ j) (mem_univ u)⟩
  have hle : (univ.image (a ∘ j)).card ≤ (univ.image a).card := card_le_card hsub
  have hnotmem : none ∉ ((univ.image a) \ (univ.image (a ∘ j))).image some := by
    simp
  have hcard : (univ.image (fuseLabels j a ∘ l)).card =
      (univ.image a).card - (univ.image (a ∘ j)).card + 1 := by
    rw [fuseLabels_image j l cover hit a, card_insert_of_not_mem hnotmem,
      card_image_of_injective _ (Option.some_injective α), card_sdiff hsub]
  exact_mod_cast (show (univ.image a).card - 1 =
      ((univ.image (a ∘ j)).card - 1) + ((univ.image (fuseLabels j a ∘ l)).card - 1) by omega)

#print axioms fuseLabels_rank

end RailBridge

/-!
# Rank bounds for two sets of vertices

Identify all common vertices in the second set only.
A path in the full graph can supply a connection in the first set.
The proof does not need independent states.
-/

namespace RailBridge
open Finset

variable {I U W V E D B : Type} [Fintype I] [Fintype V] [Fintype W] [Fintype U]
    {g : E → V × V} {S : I → Finset E} {p : I → ℝ} {t : ℝ}
    {g₁ : D → U × U} {S₁ : I → Finset D}
    {g₂ : B → W × W} {S₂ : I → Finset B}

/-- A rank bound on the specified vertices and a bound after contraction give the full bound. -/
theorem RankBound.splice (j : U → V) (l : W → V)
    (cover : ∀ v, (∃ u, j u = v) ∨ ∃ w, l w = v) (hit : ∃ u w, j u = l w)
    (h₁ : RankBound g₁ S₁ p t) (h₂ : RankBound g₂ S₂ p t)
    (hi : ∀ i (z : V → Bool), (∀ e ∈ S i, z (g e).1 = z (g e).2) →
      ∀ e ∈ S₁ i, z (j (g₁ e).1) = z (j (g₁ e).2))
    (ho : ∀ i (z : V → Bool), (∀ e ∈ S i, z (g e).1 = z (g e).2) →
      (∀ u v, z (j u) = z (j v)) →
      ∀ e ∈ S₂ i, z (l (g₂ e).1) = z (l (g₂ e).2)) :
    RankBound g S p t := by
  intro α _ h f hc hf
  have hr₁ := h₁ (h ∘ j) (fun i => f i ∘ j) (by
    intro i e he
    let z (v : V) := decide (f i (j (g₁ e).1) = f i v)
    have hz := hi i z (fun d hd => by simp [z, hc i d hd]) e he
    simpa [z] using hz) (fun i _ _ => hf i _ _)
  have hr₂ := h₂ (fuseLabels j h ∘ l) (fun i => fuseLabels j (f i) ∘ l) (by
    intro i e he
    let z (v : V) := decide (fuseLabels j (f i) (l (g₂ e).1) = fuseLabels j (f i) v)
    have hz := ho i z (fun d hd => by simp [z, fuseLabels, hc i d hd])
      (fun u v => by simp [z, fuseLabels_same]) e he
    simpa [z] using hz) (fun i _ _ => fuseLabels_coarse j (hf i) _ _)
  simp only [fuseLabels_rank j l cover hit, mul_add, add_mul, sum_add_distrib]
  exact add_le_add hr₁ hr₂

#print axioms RankBound.splice

end RailBridge

/-!
# Rank across a separator

The two local tests can use temporary edges between separator vertices.
A third test pays for the connections that remain necessary on the separator itself.
-/

namespace RailBridge
open Finset

variable {V U L R I E D B C : Type} [Fintype V] [Fintype U] [Fintype L] [Fintype R] [Fintype I]
    {g : E → V × V} {S : I → Finset E} {p : I → ℝ} {t : ℝ}
    {d : D → U × U} {T : I → Finset D}
    {a : B → L × L} {X : I → Finset B} {b : C → R × R} {Y : I → Finset C}

/-- A test on the common vertices lets the two local graphs use temporary edges there. -/
theorem RankBound.amalgam [Nonempty U] (j : U → V) (l : L → V) (r : R → V)
    (cover : ∀ v, (∃ x, l x = v) ∨ ∃ y, r y = v) (hit : ∃ x y, l x = r y)
    (h₀ : RankBound d T p t) (h₁ : RankBound a X p t) (h₂ : RankBound b Y p t)
    (hi : ∀ i (z : V → Bool), (∀ e ∈ S i, z (g e).1 = z (g e).2) →
      ∀ e ∈ T i, z (j (d e).1) = z (j (d e).2))
    (hl : ∀ i (z : V → Bool), (∀ e ∈ S i, z (g e).1 = z (g e).2) →
      (∀ u v, z (j u) = z (j v)) → ∀ e ∈ X i, z (l (a e).1) = z (l (a e).2))
    (hr : ∀ i (z : V → Bool), (∀ e ∈ S i, z (g e).1 = z (g e).2) →
      (∀ u v, z (j u) = z (j v)) → ∀ e ∈ Y i, z (r (b e).1) = z (r (b e).2)) :
    RankBound g S p t := by
  classical
  let F (i : I) := (X i).image (fun e => (l (a e).1, l (a e).2)) ∪
    (Y i).image (fun e => (r (b e).1, r (b e).2))
  have hF : RankBound id F p t := by
    intro α _ h f hc hf
    exact h₁.splice l r cover hit h₂
      (g := id) (S := F)
      (fun i _ hz e he => hz _ (mem_union_left _ (mem_image_of_mem _ he)))
      (fun i _ hz _ e he => hz _ (mem_union_right _ (mem_image_of_mem _ he)))
      h f hc hf
  obtain ⟨u⟩ := ‹Nonempty U›
  intro α _ h f hc hf
  refine h₀.splice j id (fun v => Or.inr ⟨v,rfl⟩) ⟨u, j u, rfl⟩ hF hi ?_ h f hc hf
  intro i z hz he e heF
  rcases mem_union.mp heF with heF | heF
  · obtain ⟨b', hmem, rfl⟩ := mem_image.mp heF
    exact hl i z hz he b' hmem
  · obtain ⟨b', hmem, rfl⟩ := mem_image.mp heF
    exact hr i z hz he b' hmem

#print axioms RankBound.amalgam

end RailBridge

/-! A rank bound holds on a new index set when the weighted sums are equal. -/

namespace RailBridge
open Finset

variable {I K V E : Type} [Fintype I] [Fintype K] [Fintype V]
    {g : E → V × V} {S : K → Finset E} {p : K → ℝ} {t : ℝ}

/-- Move a rank bound along an index map with equal weighted sums. -/
theorem RankBound.reindex (hb : RankBound g S p t) (ht : 0 ≤ t)
    {q : I → ℝ} (hq : ∀ i, 0 ≤ q i) (r : I → K)
    (he : ∀ c : K → ℝ, (∑ i, q i * c (r i)) = ∑ k, p k * c k) :
    RankBound g (fun i => S (r i)) q t := by
  intro α _ h f hS hf
  classical
  let H : V → I → Option α := fun v _ => some (h v)
  let F : K → V → I → Option α := fun k v i => if k = r i then some (f i v) else none
  have hH : (univ.image H).card ≤ (univ.image h).card := by
    simpa only [H, Function.comp_def, image_image] using
      card_image_le (s := univ.image h) (f := fun a (_ : I) => some a)
  have hF (i : I) : (univ.image (f i)).card ≤ (univ.image (F (r i))).card := by
    have heq : (some : α → Option α) ∘ f i = (fun φ : I → Option α => φ i) ∘ F (r i) :=
      funext fun v => by simp [F]
    rw [← card_image_of_injective _ (Option.some_injective α), image_image, heq, ← image_image]
    exact card_image_le
  have hmono {a b : ℕ} (hab : a ≤ b) : ((a - 1 : ℕ) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_right hab 1)
  calc ∑ i, q i * (((univ.image (f i)).card - 1 : ℕ) : ℝ)
      ≤ ∑ i, q i * (((univ.image (F (r i))).card - 1 : ℕ) : ℝ) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmono (hF i)) (hq i)
    _ = ∑ k, p k * (((univ.image (F k)).card - 1 : ℕ) : ℝ) :=
        he fun k => (((univ.image (F k)).card - 1 : ℕ) : ℝ)
    _ ≤ (((univ.image H).card - 1 : ℕ) : ℝ) * t := hb H F
        (fun k e hm => funext fun i => by
          by_cases hk : k = r i <;> simp [F, hk]; exact hS i e (hk ▸ hm : e ∈ S (r i)))
        (fun k u v huv => funext fun i => by
          simp only [F, hf i u v (Option.some.inj (congrFun huv i))])
    _ ≤ (((univ.image h).card - 1 : ℕ) : ℝ) * t := mul_le_mul_of_nonneg_right (hmono hH) ht

#print axioms RankBound.reindex
end RailBridge

namespace RailBridge
open Finset

variable {L E I W : Type} [Fintype L] [Fintype I] [Fintype W]

/-- A joint distribution can have a different index set for each piece.
Keep the two colors of each sample together. -/
theorem RankBound.samples {a : E → L × L} {X : I × Bool → Finset E} {p : I → ℝ}
    (ha : RankBound a X (fun i => p i.1) (1/3)) {q : W → ℝ} (hq : ∀ w, 0 ≤ q w) (s : W → I)
    (h : ∀ c : I → ℝ, (∑ w, q w * c (s w)) = ∑ i, p i * c i) :
    RankBound a (fun i : W × Bool => X (s i.1, i.2)) (fun i => q i.1) (1/3) := by
  intro α _ l f hc hf
  refine ha.reindex (by norm_num) (q := fun i : W × Bool => q i.1)
    (fun i => hq i.1) (fun i => (s i.1, i.2)) ?_ l f hc hf
  intro c
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  exact h (fun i => ∑ b, c (i,b))

#print axioms RankBound.samples

end RailBridge
