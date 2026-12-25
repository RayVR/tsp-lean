import FactorShore
import TripleParityJoin
import FourComplements

/-!
# Parity choices on a tree of components

Process a child before its parent. Its test has coefficient one at
the chosen edge of that child and zero at all later edges.
Delete at most one edge of each component. The test at each child
forces both parts of the Hamiltonian cycle to enter the branch.
-/

namespace RailBridge.FactorTree

open Finset Uniform

private theorem select_odd {J : Type} [DecidableEq J]
    (d : J → ℕ) (a : J → J → ZMod 2)
    (h : ∀ i, a i i = 1) (hl : ∀ i j, a i j ≠ 0 → i = j ∨ d i < d j)
    (S : Finset J) :
    ∃ D ⊆ S, ∀ i ∈ S, (∑ j ∈ D, a i j) = 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · exact ⟨∅,Subset.rfl,by simp⟩
    obtain ⟨i,hi,hm⟩ := exists_min_image S d hn
    obtain ⟨D,hd,he⟩ := ih (S.erase i) (erase_ssubset hi)
    have hsub := hd.trans (erase_subset i S)
    by_cases hp : (∑ j ∈ D, a i j) = 1
    · refine ⟨D,hsub,fun j hj => ?_⟩
      by_cases e : j = i
      · exact e.symm ▸ hp
      exact he j (mem_erase.mpr ⟨e,hj⟩)
    have h0 : (∑ j ∈ D, a i j) = 0 :=
      (show ∀ x : ZMod 2, x ≠ 1 → x = 0 by decide) _ hp
    refine ⟨insert i D,insert_subset hi hsub,fun j hj => ?_⟩
    rw [sum_insert (fun hi' => (mem_erase.mp (hd hi')).1 rfl)]
    by_cases e : j = i
    · subst j
      rw [h0,h,add_zero]
    have ha : a j i = 0 := by
      by_contra h'
      exact (not_lt.mpr (hm j hj)) ((hl j i h').resolve_left e)
    rw [ha,zero_add,he j (mem_erase.mpr ⟨e,hj⟩)]

variable {V E W : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A D : Finset E} {c : V → W}

omit [Fintype V] [DecidableEq V] in
/-- Removal of one edge per component of an even graph preserves the components. -/
private theorem preserve (he : EvenState g Aᶜ)
    (hb : ∀ e ∈ Aᶜ, c (g e).1 = c (g e).2)
    (hd : ∀ e ∈ D, ∀ q ∈ D, c (g e).1 = c (g q).1 → e = q)
    (f : V → Bool) (hf : ∀ e ∈ Aᶜ \ D, f (g e).1 = f (g e).2) :
    ∀ e ∈ Aᶜ, f (g e).1 = f (g e).2 := by
  classical
  intro e he'
  by_cases h : e ∈ D
  · let z (v : V) : ZMod 2 := if c v = c (g e).1 ∧ f v then 1 else 0
    have hz := he z
    rw [sum_eq_single_of_mem e he'] at hz
    · rw [show z (g e).1 = (if f (g e).1 then 1 else 0) by simp [z],
        show z (g e).2 = (if f (g e).2 then 1 else 0) by simp [z,hb _ he']] at hz
      revert hz
      cases f (g e).1 <;> cases f (g e).2 <;> decide
    intro b hB hn
    by_cases hc : c (g b).1 = c (g e).1
    · have h' : b ∉ D := fun hh => hn (hd b hh e h hc)
      have hval := hf b (mem_sdiff.mpr ⟨hB,h'⟩)
      have hh : z (g b).1 = z (g b).2 := by simp [z,hb _ hB,hval]
      rw [hh,← two_mul,show (2 : ZMod 2) = 0 from rfl,zero_mul]
    simp [z,← hb _ hB,hc]
  exact hf e (mem_sdiff.mpr ⟨he',h⟩)

omit [DecidableEq V] [Fintype E] in
private theorem complete (hc : Connected g A) (D : Finset E) :
    ∃ X ⊆ A, ∀ f : V → ZMod 2,
      (∑ e ∈ X, (f (g e).1 + f (g e).2)) = ∑ e ∈ D, (f (g e).1 + f (g e).2) := by
  obtain ⟨X,hx⟩ := subset_parity_exists (fun e : ↥A => g e)
    (fun f hf => hc f (fun e he => hf ⟨e,he⟩))
    (fun f => ∑ e ∈ D, (f (g e).1 + f (g e).2)) (by
      intro f u
      rw [← sum_add_distrib]
      exact sum_congr rfl fun e _ => add_add_add_comm _ _ _ _) (by
      simp [show (1 : ZMod 2) + 1 = 0 by decide])
  refine ⟨X.image Subtype.val,?_,fun f => ?_⟩
  · intro e he
    obtain ⟨e,_,rfl⟩ := mem_image.mp he
    exact e.property
  rw [sum_image (Subtype.val_injective.injOn)]
  exact hx f

omit [Fintype V] [DecidableEq V] in
private theorem link_connected (hc : Connected g A)
    (he : EvenState g Aᶜ)
    (hb : ∀ e ∈ Aᶜ, c (g e).1 = c (g e).2)
    (hj : ∀ f : V → Bool, (∀ e ∈ Aᶜ, f (g e).1 = f (g e).2) →
      ∀ u v, c u = c v → f u = f v)
    {p : W → W} {r : W} (hr : p r = r)
    (ht : ∀ e ∈ A, c (g e).1 = c (g e).2 ∨
      p (c (g e).1) = c (g e).2 ∨ p (c (g e).2) = c (g e).1)
    (hd : ∀ e ∈ D, ∀ q ∈ D, c (g e).1 = c (g q).1 → e = q)
    (z : {i : W // i ≠ r} → V → ZMod 2)
    (hz : ∀ i, ∀ e ∈ A, z i (g e).1 + z i (g e).2 ≠ 0 →
      (c (g e).1 = i.val ∧ c (g e).2 = p i.val) ∨
      (c (g e).2 = i.val ∧ c (g e).1 = p i.val))
    {X : Finset E} (hx : X ⊆ A)
    (hs : ∀ i, (∑ e ∈ X, (z i (g e).1 + z i (g e).2)) = 1) :
    Connected g (X ∪ (Aᶜ \ D)) := by
  intro f hf
  have hf' := hj f (preserve he hb hd f (fun e ht => hf e (mem_union_right _ ht)))
  have link (x y : V) (hxy : p (c x) = c y) : f x = f y := by
    by_cases h : c x = r
    · exact hf' x y (by rw [← hxy,h,hr])
    let i : {i : W // i ≠ r} := ⟨c x,h⟩
    obtain ⟨e,ht',he'⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ e ∈ X, (z i (g e).1 + z i (g e).2)) ≠ 0 by rw [hs i]; decide)
    have eq := hf e (mem_union_left _ ht')
    rcases hz i e (hx ht') he' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact (hf' x _ h₁.symm).trans (eq.trans (hf' _ y (h₂.trans hxy)))
    exact (hf' x _ h₁.symm).trans (eq.symm.trans (hf' _ y (h₂.trans hxy)))
  refine hc f (fun e ha => ?_)
  rcases ht e ha with h|h|h
  · exact hf' _ _ h
  · exact link _ _ h
  exact (link _ _ h).symm

/-- Split a Hamiltonian cycle into two parts. The same edges of the second
factor complete each part to a connected spanning even graph. -/
theorem two_parts [Fintype W] (hc : Connected g A)
    (hdeg : ∀ q : V → ℕ, (∑ e ∈ A, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v)
    (h4 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    (he : EvenState g Aᶜ) (hs : Function.Surjective c)
    (hb : ∀ e ∈ Aᶜ, c (g e).1 = c (g e).2)
    (hj : ∀ f : V → Bool, (∀ e ∈ Aᶜ, f (g e).1 = f (g e).2) →
      ∀ u v, c u = c v → f u = f v)
    {p : W → W} {d : W → ℕ} {r : W} (hr : p r = r)
    (hd : ∀ i, i ≠ r → d (p i) < d i)
    (ht : ∀ e ∈ A, c (g e).1 = c (g e).2 ∨
      p (c (g e).1) = c (g e).2 ∨ p (c (g e).2) = c (g e).1) :
    ∃ Y : Finset E, EvenState g Y ∧ Connected g Y ∧ Connected g (symmDiff A Y) := by
  classical
  let J := {i : W // i ≠ r}
  choose u b hb' hi hu hdep hz using fun i : J =>
    branch_cut hc hdeg h4 hs hb hj hr hd ht i.val i.property
  let z (i : J) (v : V) : ZMod 2 := if u i v then 1 else 0
  let a (i j : J) := z i (g (b j)).1 + z i (g (b j)).2
  have h₁ (i : J) : a i i = 1 := by
    have h := hu i
    unfold a z
    revert h
    cases u i (g (b i)).1 <;> cases u i (g (b i)).2 <;> decide
  have h₂ (i j : J) (ha : a i j ≠ 0) : i = j ∨ d i.val < d j.val := by
    have hne : u i (g (b j)).1 = true ∨ u i (g (b j)).2 = true := by
      by_contra! h
      simp [a,z,h] at ha
    have h : c (g (b j)).1 = i.val ∨ d i.val < d (c (g (b j)).1) := by
      rcases hne with e|e
      · exact hdep i _ e
      rw [hb _ (hb' j)]
      exact hdep i _ e
    rw [hi] at h
    exact h.imp_left (fun e => Subtype.ext e.symm)
  obtain ⟨D,_,hD⟩ := select_odd (fun i : J => d i.val) a h₁ h₂ univ
  let T := D.image b
  have hT : T ⊆ Aᶜ := by
    intro e he'
    obtain ⟨j,_,rfl⟩ := mem_image.mp he'
    exact hb' j
  have hdistinct : ∀ e ∈ T, ∀ q ∈ T, c (g e).1 = c (g q).1 → e = q := by
    intro e he' q hq h
    obtain ⟨i,_,rfl⟩ := mem_image.mp he'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    rw [hi,hi] at h
    exact congrArg b (Subtype.ext h)
  have hinj : Function.Injective b := by
    intro i j h
    apply Subtype.ext
    rw [← hi i,h,hi]
  obtain ⟨X,hx,hsum⟩ := complete hc T
  have hA := evenState_of_deg_two hdeg
  have test (i : J) : (∑ e ∈ X, (z i (g e).1 + z i (g e).2)) = 1 := by
    rw [hsum]
    unfold T
    rw [sum_image hinj.injOn]
    exact hD i (mem_univ i)
  have other (i : J) : (∑ e ∈ A \ X, (z i (g e).1 + z i (g e).2)) = 1 := by
    have h := sum_sdiff hx (f := fun e => z i (g e).1 + z i (g e).2)
    rw [test,hA (z i)] at h
    exact (show ∀ x : ZMod 2, x + 1 = 0 → x = 1 by decide) _ h
  have hlink (i : J) (e) (ha : e ∈ A) (hn : z i (g e).1 + z i (g e).2 ≠ 0) :=
    hz i e ha (by
      intro h
      have hh : z i (g e).1 = z i (g e).2 := by simp [z,h]
      rw [hh,← two_mul,show (2 : ZMod 2) = 0 from rfl,zero_mul] at hn
      contradiction)
  let B := Aᶜ \ T
  have hAB : Disjoint A B := disjoint_left.mpr fun _ ha h =>
    (mem_compl.mp (mem_sdiff.mp h).1) ha
  refine ⟨X ∪ B,?_,link_connected hc he hb hj hr ht hdistinct z hlink hx test,?_⟩
  · intro f
    rw [sum_union (hAB.mono_left hx),hsum,add_comm]
    exact (sum_sdiff hT).trans (he f)
  have heq : symmDiff A (X ∪ B) = (A \ X) ∪ B := by
    ext e
    by_cases ha : e ∈ A
    · have h : e ∉ B := disjoint_left.mp hAB ha
      simp [mem_symmDiff,ha,h]
    have h : e ∉ X := mt (@hx e) ha
    simp [mem_symmDiff,ha,h]
  rw [heq]
  exact link_connected hc he hb hj hr ht hdistinct z hlink sdiff_subset other

#print axioms two_parts

end RailBridge.FactorTree
