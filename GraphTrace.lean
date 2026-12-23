import ColorTrace
import PairFold

/-!
# The trace bound on a graph with a partition

Use the oriented incidence matrix of the quotient. Delete one column.
A coarser partition gives a subspace of its column space. The two
color classes give two such subspaces on disjoint sets of rows.
-/

namespace RailBridge.Paired
open Matrix Finset
open scoped Matrix Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {a : E → V × V} {f g : V → V} {o : V}

private abbrev Labels (f : V → V) (o : V) :=
  ↥((univ.image f).erase (f o))

private theorem card_labels (f : V → V) (o : V) :
    Fintype.card (Labels f o) = (univ.image f).card - 1 := by
  rw [Fintype.card_coe,card_erase_of_mem (mem_image_of_mem f (mem_univ _))]

private def rowValue (v : V) (i : Labels f o) : ℝ :=
  if f v = i.val then 1 else 0

private def gradients (a : E → V × V) (f : V → V) (o : V) : Matrix E (Labels f o) ℝ :=
  Matrix.of fun e i => rowValue (a e).1 i - rowValue (a e).2 i

private def value (x : Labels f o → ℝ) (v : V) := ∑ i, rowValue v i * x i

private theorem value_root (x : Labels f o → ℝ) : value x o = 0 := by
  refine sum_eq_zero fun i _ => ?_
  simp [rowValue,(mem_erase.mp i.property).1.symm]

private theorem value_label (x : Labels f o → ℝ) {v : V} (i : Labels f o) (hi : f v = i.val) :
    value x v = x i := by
  rw [value,sum_eq_single_of_mem i (mem_univ _)]
  · simp [rowValue,hi]
  intro j _ hne
  simp [rowValue,hi,show i.val ≠ j.val from fun h => hne (Subtype.ext h.symm)]

omit [Fintype E] [DecidableEq E] in
private theorem gradient_value (x : Labels f o → ℝ) (e : E) :
    (gradients a f o *ᵥ x) e = value x (a e).1 - value x (a e).2 := by
  simp only [gradients,mulVec,dotProduct,of_apply,sub_mul,sum_sub_distrib,value]

omit [Fintype E] in
private theorem gradient_inj {S T : Finset E} (ht : Connected a (S ∪ T))
    (hs : ∀ e ∈ S, f (a e).1 = f (a e).2) (o : V) :
    ∀ x, keepRows T (gradients a f o) *ᵥ x = 0 → x = 0 := by
  intro x hx
  have he (e : E) (h : e ∈ S ∪ T) : value x (a e).1 = value x (a e).2 := by
    rcases mem_union.mp h with h|h
    · simp [value,rowValue,hs e h]
    rw [← sub_eq_zero,← gradient_value]
    simpa [mulVec,dotProduct,keepRows,h] using congrFun hx e
  funext i
  obtain ⟨v,_,hv⟩ := mem_image.mp (mem_erase.mp i.property).2
  have hu := ht (fun u => decide (value x u = 0)) (fun e h => by dsimp only; rw [he e h]) v o
  simpa [value_root,value_label x i hv] using hu

private theorem gradient_det (h : Connected a univ) (f : V → V) (o : V)
    {u : E → ℝ} (hu : ∀ e, 0 < u e) :
    let A := diagonal u * gradients a f o
    0 < (Aᵀ * A).det := by
  apply (gram_positive (weighted_inj hu ?_)).det_pos
  simpa only [keep_univ] using gradient_inj (S := ∅) (T := univ) (f := f)
    (by rwa [empty_union]) (by simp) o

private theorem value_coarse (h : ∀ v, g (f v) = g v) (v : V) (i : Labels g o) :
    value (o := o) (f := f) (fun j => rowValue j.val i) v = rowValue v i := by
  by_cases hv : f v = f o
  · have hg : g v = g o := by rw [← h v,hv,h]
    have he : value (o := o) (f := f) (fun j => rowValue j.val i) v =
        value (o := o) (f := f) (fun j => rowValue j.val i) o := by simp [value,rowValue,hv]
    rw [he,value_root]
    simp [rowValue,hg,(mem_erase.mp i.property).1.symm]
  let k : Labels f o := ⟨f v,mem_erase.mpr ⟨hv,mem_image_of_mem _ (mem_univ _)⟩⟩
  rw [value_label _ k rfl]
  simp [rowValue,k,h]

private theorem coarser (h : ∀ v, g (f v) = g v) (u : E → ℝ) (a : E → V × V) (o : V) :
    ∃ T, (diagonal u * gradients a f o) * T = diagonal u * gradients a g o := by
  refine ⟨Matrix.of fun (j : Labels f o) (i : Labels g o) => rowValue j.val i,?_⟩
  rw [Matrix.mul_assoc]
  congr 1
  ext e i
  exact (gradient_value (a := a) (f := f) (o := o) (fun j => rowValue j.val i) e).trans
    (congrArg₂ (· - ·) (value_coarse h _ i) (value_coarse h _ i))


/-- The signs of the two colors. -/
def shade (x : Bool) : ℝ := if x then -1 else 1

theorem shade_square (x : Bool) : shade x * shade x = 1 := by cases x <;> simp [shade]

private theorem subspace_trace (ha : Connected a univ) (o : V)
    {u : E → ℝ} (hu : ∀ e, 0 < u e) {x : E → Bool} {l : Bool → V → V}
    (hl : ∀ b v, l b (f v) = l b v)
    (he : ∀ b e, x e = b → l b (a e).1 = l b (a e).2) :
    (∑ b, (((univ.image (l b)).card - 1 : ℕ) : ℝ)) ≤
      ∑ i, ∑ j, shade (x i) * shade (x j) *
        columnProjection (diagonal u * gradients a f o) i j ^ 2 := by
  rw [Fintype.sum_bool,← card_labels _ o,← card_labels _ o]
  apply color_trace (gradient_det ha f o hu) (gradient_det ha (l true) o hu)
    (gradient_det ha (l false) o hu) (coarser (hl true) u a o) (coarser (hl false) u a o)
  · ext e j
    cases h : x e
    · simp [diagonal_mul,shade,h]
    simp [diagonal_mul,shade,h,gradients,rowValue,he _ _ h]
  ext e j
  cases h : x e
  · simp [diagonal_mul,shade,h,gradients,rowValue,he _ _ h]
  simp [diagonal_mul,shade,h]

variable {I : Type} [Fintype I] {x : I → E → Bool} {p : I → ℝ}

private theorem trace_bound (ha : Connected a univ) (o : V)
    {u : E → ℝ} (hu : ∀ e, 0 < u e) {c t : ℝ} (hc : c ≤ 1)
    (ht : ∀ i, columnProjection (diagonal u * gradients a f o) i i ≤ t)
    (hp : ∀ i, 0 ≤ p i)
    (hpair : ∀ e d, e ≠ d → f (a e).1 ≠ f (a e).2 → f (a d).1 ≠ f (a d).2 →
      ∑ i, p i * (shade (x i e) * shade (x i d)) ≤ c * ∑ i, p i)
    {l : I × Bool → V → V} (hl : ∀ k v, l k (f v) = l k v)
    (he : ∀ i b e, x i e = b → l (i,b) (a e).1 = l (i,b) (a e).2) :
    (∑ k, p k.1 * (((univ.image (l k)).card - 1 : ℕ) : ℝ)) ≤
      (∑ i, p i) * (c + (1-c)*t) * (((univ.image f).card - 1 : ℕ) : ℝ) := by
  have he' (e) (h : ∃ k, (diagonal u * gradients a f o) e k ≠ 0) : f (a e).1 ≠ f (a e).2 := by
    rintro h'
    obtain ⟨k,hk⟩ := h
    exact hk (by simp [gradients,rowValue,diagonal_mul,h'])
  rw [Fintype.sum_prod_type,← card_labels f o]
  refine le_trans ?_ (mean_trace (gradient_det ha f o hu) hc ht hp
    (d := fun i e => shade (x i e)) (fun _ _ => shade_square _)
    (fun e d h a b => hpair e d h (he' _ a) (he' _ b)))
  refine sum_le_sum fun i _ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (subspace_trace (l := fun b => l (i,b)) (x := x i) ha o hu
      (fun b => hl (i,b)) (he i)) (hp i)

open Filter Topology in
/-- Suppose that each row is in at most b of the k connections.
Let c bound the sign correlations. The mean loss of rank in the two colors
is at most c + (1 − c)b/k for each unit of rank. -/
theorem trace_rank (ha : Connected a univ) (o : V)
    {k b : ℕ} (hb : b < k) {F : Fin k → Finset E} {S : Finset E}
    (hf : ∀ j, Connected a (S ∪ F j)) (hs : ∀ e ∈ S, f (a e).1 = f (a e).2)
    (hcount : ∀ e, (univ.filter fun j => e ∈ F j).card ≤ b)
    {c : ℝ} (hc : c ≤ 1) (hp : ∀ i, 0 ≤ p i)
    (hpair : ∀ e d, e ≠ d → f (a e).1 ≠ f (a e).2 → f (a d).1 ≠ f (a d).2 →
      ∑ i, p i * (shade (x i e) * shade (x i d)) ≤ c * ∑ i, p i)
    {l : I × Bool → V → V} (hl : ∀ m v, l m (f v) = l m v)
    (he : ∀ i j e, x i e = j → l (i,j) (a e).1 = l (i,j) (a e).2) :
    (∑ m, p m.1 * (((univ.image (l m)).card - 1 : ℕ) : ℝ)) ≤
      (∑ i, p i) * (c + (1-c)*((b : ℝ) / k)) * (((univ.image f).card - 1 : ℕ) : ℝ) := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hb
  have hlt : (b : ℝ) / k < 1 := by rw [div_lt_iff₀ hk,one_mul]; exact_mod_cast hb
  let D (t : ℝ) := (∑ i, p i) * (c + (1-c)*t) * (((univ.image f).card - 1 : ℕ) : ℝ)
  have hd : Continuous D := by unfold D; fun_prop
  apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi ((b:ℝ)/k))
    (hd.tendsto _))
  refine mem_of_superset (Ioo_mem_nhdsGT hlt) ?_
  rintro t ⟨ht,ht'⟩
  have hj : ∀ z, gradients a f o *ᵥ z = 0 → z = 0 := by
    simpa only [keep_univ] using gradient_inj (S := ∅) (T := univ) (f := f)
      (by rwa [empty_union]) (by simp) o
  obtain ⟨u,hu,hu'⟩ := balance_columns (F := F) hj (fun j => gradient_inj (hf j) hs o)
    hcount (lt_of_le_of_lt (by positivity) ht) ht' (by
      rw [Fintype.card_fin,mul_comm]
      exact (div_lt_iff₀ hk).mp ht)
  exact trace_bound ha o hu hc hu' hp hpair hl he

#print axioms trace_rank

end
end RailBridge.Paired
