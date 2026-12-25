import NamesOnPaths

/-!
# A parity test for a specified set of class names

The function on an edge has the same value on its two classes.
At each vertex the three functions sum to zero on all classes.
Evaluate the function of one edge on the two classes of a second edge.
The sum of these values over the vertices must vanish.
-/

namespace RailBridge.CycleClasses

open Finset Binary Paired

local notation "𝔽" => ZMod 2
variable {V E A : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {a b : E → A}

private theorem product_at_pair (x y z w c : 𝔽) (hx : x + z = c) (hy : y + w = c) :
    x*z + y*w = (x+y)*(c+1) := by
  revert x y z w c
  decide

private theorem local_test (hd : ∀ e, a e ≠ b e)
    (h : ∀ t : A → 𝔽, Flow g (fun e => t (a e) + t (b e)))
    (f : E → A → 𝔽) (he : ∀ e, f e (a e) = f e (b e))
    (v : V) (i j k : E) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hs : star g v = {i,j,k}) (hf : ∀ x, f i x + f j x + f k x = 0) :
    f i (a i) + f j (a j) + f k (a k) = f i (a j) + f i (b j) := by
  have ht (t : A → 𝔽) : (t (a i) + t (b i)) + (t (a j) + t (b j)) +
      (t (a k) + t (b k)) = 0 := by
    simpa [hs,hij,hik,hjk,add_assoc] using Turns.flow_stars.mp (h t) v
  have hzero : ∀ x y : 𝔽, x + y = 0 → x = y := by decide
  have hc : ∀ x, f i x + f j x = f k x := fun x => hzero _ _ (hf x)
  have hi := ht (f i)
  have hj := ht (f j)
  rw [he,CharTwo.add_self_eq_zero,zero_add] at hi
  rw [he j,CharTwo.add_self_eq_zero,add_zero] at hj
  have h1 := hzero _ _ hi
  have h2 := hzero _ _ hj
  have h3 : f j (a k) + f j (b k) = f i (a k) + f i (b k) := by
    have hh : ∀ x y z w : 𝔽, x+z = y+w → z+w = x+y := by decide
    exact hh _ _ _ _ (by rw [hc,hc,he])
  by_cases hz : f i (a k) + f i (b k) = 0
  · have hv : (star g v).card = 3 := by simp [hs,hij,hik,hjk]
    have hk : k ∈ star g v := by simp [hs]
    have hconst (t : A → 𝔽) (x) (hx : x ∈ star g v)
        (ti : t (a i) = t (b i)) (tj : t (a j) = t (b j)) (tk : t (a k) = t (b k)) :
        t (a x) = t (a k) := by
      apply names_at_vertex hd h hv t _ hx hk
      intro e hem
      simp only [hs,mem_insert,mem_singleton] at hem
      rcases hem with rfl|rfl|rfl <;> assumption
    rw [hconst (f i) i (by simp [hs]) (he i) (hzero _ _ (h1.trans hz)) (hzero _ _ hz),
      hconst (f j) j (by simp [hs]) (hzero _ _ (h2.trans (h3.trans hz))) (he j)
        (hzero _ _ (h3.trans hz)),hf,h1,hz]
  have hp := ht (fun x => f i x * f j x)
  rw [← he i,← he j,← mul_add,← add_mul,
    product_at_pair _ _ _ _ _ (hc _) ((hc _).trans (he k).symm),h1,h2,h3] at hp
  rw [h1]
  exact (show ∀ a b c d : 𝔽, d ≠ 0 → a*d+d*b+d*(c+1) = 0 → a+b+c = d by decide)
    _ _ _ _ hz hp

/-- The test works for any number of classes. The two selected edges can vary with the vertex. -/
theorem class_obstruction (hd : ∀ e, a e ≠ b e)
    (h : ∀ t : A → 𝔽, Flow g (fun e => t (a e) + t (b e)))
    (f : E → A → 𝔽) (he : ∀ e, f e (a e) = f e (b e))
    (i j k : V → E) (hij : ∀ v, i v ≠ j v) (hik : ∀ v, i v ≠ k v) (hjk : ∀ v, j v ≠ k v)
    (hs : ∀ v, star g v = {i v,j v,k v})
    (hf : ∀ v x, f (i v) x + f (j v) x + f (k v) x = 0) :
    ∑ v, (f (i v) (a (j v)) + f (i v) (b (j v))) = 0 := by
  refine Eq.trans ?_ (sum_stars g (fun e => f e (a e)))
  apply sum_congr rfl
  intro v _
  simpa [hs,hij,hik,hjk,add_assoc] using
    (local_test hd h f he v _ _ _ (hij v) (hik v) (hjk v) (hs v) (hf v)).symm

#print axioms class_obstruction

end RailBridge.CycleClasses
