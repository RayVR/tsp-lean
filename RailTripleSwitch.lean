import RailPairings

/-!
# Join the strands and compensate on the other paths

Parity permits a choice of pairs that connects all cities.
On an unmarked path the first edge remains in the tour.
Either pairing at that end gives the same connectivity.
-/

namespace RailBridge.Subdivision.Triangles

open Finset CircuitSwitch TSPRealTours

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    {R : Equiv.Perm (I × Bool)} {D : Finset I} {S : Finset (I × Bool)}

private theorem rail_constant (f : City I (n+2) → Bool)
    (hf : CircuitSwitch.Fixed (fixedEdge n R D S) f)
    (hflat : ∀ i ∈ active D S, Flat (f ∘ site n R i)) (i : I) (s : Fin (n+3)) :
    f (i,s) = f (i,0) := by
  have hfirst : f (inner n (i,false)) = f (i,0) ∧ f (third n i) = f (i,0) := by
    by_cases ha : i ∈ active D S
    · have h := hflat i ha
      simp [Flat,site] at h
      exact ⟨h.2.2.symm.trans h.1,h.2.1.symm.trans h.1⟩
    have hd : i ∉ D := fun hi => ha (mem_active.mpr (.inl hi))
    have h1 := hf (.inr (.inl ⟨i,by simp [hd]⟩))
    have h2 := hf (.inr (.inr (.inl ⟨i,by simp [ha]⟩)))
    exact ⟨h1.symm,h2.symm.trans h1.symm⟩
  suffices ∀ m : ℕ, ∀ t : Fin (n+3), t.val = m → f (i,t) = f (i,0) from this s.val s rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro t ht
    match m with
    | 0 =>
      rw [show t = 0 from Fin.ext ht]
    | 1 =>
      rw [show t = (0 : Fin (n+2)).succ from Fin.ext ht]
      exact hfirst.1
    | 2 =>
      rw [show t = (0 : Fin (n+1)).succ.succ from Fin.ext ht]
      exact hfirst.2
    | m + 3 =>
      let a : Fin n := ⟨m,by omega⟩
      have he := hf (.inl (i,a))
      simp only [fixedEdge,tailEdge] at he
      rw [show t = a.succ.succ.succ from Fin.ext ht,← he]
      refine ih _ ?_ _ rfl
      split <;> simp [a]

private theorem Selection.all_flat (h : Selection R D S) (f : City I (n+2) → Bool)
    (hf : CircuitSwitch.Fixed (fixedEdge n R D S) f)
    (hflat : ∀ i ∈ active D S, Flat (f ∘ site n R i)) : ∀ u v, f u = f v := by
  have hc := rail_constant f hf hflat
  let g := fun i => f (i,0)
  have hp (p : I × Bool) : g p.1 = f (tip _ p) := (hc p.1 _).symm
  have hcap (p : I × Bool) (hsel : p ∈ S ∨ p.1 ∈ D) : g p.1 = g (R p).1 := by
    rw [hp (R p)]
    obtain ⟨i,b⟩ := p
    cases b
    · exact (hflat i (mem_active.mpr hsel.symm)).1.symm
    · rcases hsel with hs | hd
      · exact (hp (i,true)).trans (hf (.inr (.inr (.inr (.inl ⟨i,by simp [hs]⟩)))))
      · have hi : g i = f (inner n (i,true)) := (hc i _).symm
        exact hi.trans (hf (.inr (.inr (.inr (.inr ⟨i,hd⟩)))))
  rintro ⟨i,s⟩ ⟨j,t⟩
  exact (hc i s).trans ((h.connected g hcap i j).trans (hc j t).symm)

private theorem free_pair {d : Bool} {f : City I (n+2) → Bool}
    (hf : CircuitSwitch.Fixed (fixedEdge n R D S) f) {i : I} (hi : i ∉ D)
    (hp : Pairs d (f ∘ site n R i)) : Flat (f ∘ site n R i) := by
  have he : f (tip _ (i,false)) = f (inner n (i,false)) := hf (.inr (.inl ⟨i,by simp [hi]⟩))
  cases d <;> simp [Pairs,Flat,site,he] at hp ⊢ <;> simp [hp.1,hp.2]

/-- The matched choices suffice for connectivity. All remaining choices are free. -/
theorem Selection.join (h : Selection R D S) (n : ℕ) :
    ∃ F : Finset I, F ⊆ D ∧ ∀ d : I → Bool, (∀ i ∈ D, d i = decide (i ∈ F)) →
      Joined (fun i : ↥(active D S) => site n R i.val) (fixedEdge n R D S)
        (fun i => d i.val) := by
  let b : ↥(active D S) → Bool := fun _ => false
  have hb := balanced_of_degrees b (h.degrees (n := n) b)
  obtain ⟨d,hd,_⟩ := hb.merge univ b fun f hf ht =>
    h.all_flat f hf.1 (fun i hi => ht ⟨i,hi⟩ (mem_univ _))
  let F := D.filter fun i => ∃ hi : i ∈ active D S, d ⟨i,hi⟩
  refine ⟨F,filter_subset _ _,fun e he f hf => hd f ⟨hf.1,?_⟩⟩
  rintro ⟨i,hi⟩
  have hp : Pairs (e i) (f ∘ site n R i) := hf.2 ⟨i,hi⟩
  by_cases hD : i ∈ D
  · have heq : e i = d ⟨i,hi⟩ := by
      rw [he i hD]
      simp [F,hD,hi]
    rw [heq] at hp
    exact hp
  · exact (free_pair hf.1 hD hp).pairs _

/-- Each change on a marked path has an opposite change available in any row
with a direct cap edge at the same lower tip. -/
theorem Selection.tours (h : Selection R D S) (hR : ∀ p, p.1 ≠ (R p).1) (r : City I (n+2)) :
    ∃ F : Finset I, F ⊆ D ∧ ∀ B : Finset I, (∀ i ∈ B, (i,false) ∈ S) →
      ∃ l, IsTour r l ∧ ∀ c : City I (n+2) → City I (n+2) → ℝ, (∀ u v, c u v = c v u) →
        pathCost c r l r = initial R D S c +
          ∑ i, ((if i ∈ F then change R c i else 0) - (if i ∈ B then change R c i else 0)) := by
  haveI : Nontrivial (City I (n+2)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have := rail_card r (by omega); omega)
  obtain ⟨F,hF,hjoin⟩ := h.join n
  refine ⟨F,hF,fun B hB => ?_⟩
  let d (i : I) := if i ∈ D then decide (i ∈ F) else decide (i ∉ B)
  have hj := hjoin d (fun i hi => by simp [d,hi])
  obtain ⟨l,hl,ho⟩ := hj.tour (h.degrees _) (fixed_ne hR) (fun i => site_injective n hR i.val) r
  refine ⟨l,hl,fun c hs => ?_⟩
  rw [ho c hs,h.cost d c hs]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ D
  · have hn : (i,false) ∉ S := fun hp => h.exclusive hp hi
    have hb : i ∉ B := fun hp => hn (hB i hp)
    simp [mem_active,hi,d,hn,hb]
  have hn : i ∉ F := fun hp => hi (hF hp)
  by_cases hb : i ∈ B
  · simp [d,hi,hn,hb,hB i hb]
  · simp [mem_active,d,hi,hn,hb]

#print axioms Selection.tours

end RailBridge.Subdivision.Triangles
