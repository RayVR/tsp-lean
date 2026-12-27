import SixBlocks.Gate

/-!
# Uncross two tight cuts at an unassigned city

The two choices can fail only at two different splits of the ends.
The union and the intersection then separate blocks. The two new
cut values have a strictly smaller sum.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {B D K : Type} [Fintype B] [Fintype D] [Fintype K]
    {a : B × Hub ≃ (D ⊕ K × Bool) × Bool}

def touch (a : B × Hub ≃ (D ⊕ K × Bool) × Bool) (i : K) (t b : Bool) :=
  (a.symm (.inr (i,t),b)).1

def width (a : B × Hub ≃ (D ⊕ K × Bool) × Bool) (s : K → Option Bool) (f : B → Bool) :=
  boundary (fun e : D => baseSix a (.inl e)) f +
    ∑ i, gate (s i) (fun t b => f (touch a i t b))

omit [Fintype B] in
theorem strict_width {s : K → Option Bool} {f g : B → Bool} {i : K} (hi : s i = none)
    (hf : gate (some false) (fun t b => f (touch a i t b)) <
      gate none (fun t b => f (touch a i t b)))
    (hg : gate (some true) (fun t b => g (touch a i t b)) <
      gate none (fun t b => g (touch a i t b))) :
    let u := fun v => f v && g v
    let v := fun v => f v || g v
    PathSubtour.Nonconstant u ∧ PathSubtour.Nonconstant v ∧
      width a s u + width a s v + 2 ≤ width a s f + width a s g := by
  classical
  intro u v
  obtain ⟨h,⟨t,b,hb⟩,⟨t',b',hb'⟩⟩ := gate_strict _ _ hf hg
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp hb
  have h₃ : f (touch a i t' b') = false ∧ g (touch a i t' b') = false := by
    simpa using hb'
  refine ⟨⟨touch a i t b,touch a i t' b',by simp [u,h₁,h₂,h₃]⟩,
    ⟨touch a i t b,touch a i t' b',by simp [v,h₁,h₂,h₃]⟩,?_⟩
  let G (x : B → Bool) (j : K) := gate (s j) (fun l c => x (touch a j l c))
  let d (e : D) := baseSix a (.inl e)
  have he : boundary d u + boundary d v ≤ boundary d f + boundary d g := by
    rw [boundary,boundary,boundary,boundary,← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun e _ => (by decide : ∀ a b c d : Bool,
      jump (a && b) (c && d) + jump (a || b) (c || d) ≤ jump a c + jump b d)
      (f (d e).1) (g (d e).1) (f (d e).2) (g (d e).2)
  have hj : G u i + G v i + 2 ≤ G f i + G g i := by simpa only [G,u,v,hi] using h
  have hk : (∑ j ∈ univ.erase i, G u j) + (∑ j ∈ univ.erase i, G v j) ≤
      (∑ j ∈ univ.erase i, G f j) + (∑ j ∈ univ.erase i, G g j) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun j _ => gate_sub (s j) (fun l c => f (touch a j l c))
      (fun l c => g (touch a j l c))
  have hs (x) : width a s x = boundary d x + ((∑ j ∈ univ.erase i, G x j) + G x i) := by
    rw [sum_erase_add _ _ (mem_univ i)]
    rfl
  rw [hs,hs,hs,hs]
  omega

#print axioms strict_width

end
end RailBridge.SixBlock
