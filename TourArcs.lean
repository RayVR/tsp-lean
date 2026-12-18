import RobustTwoOptWitness

namespace SelectedCutTours
open TSPRealTours

variable {V : Type*}

/-- A different anchor does not change the cycle cost. The cost can be asymmetric. -/
theorem rotate_cost (c : V → V → ℝ) (a b : V) (p q : List V) :
    pathCost c a (p ++ b :: q) a = pathCost c b (q ++ a :: p) b := by
  rw [RobustTwoOptWitness.pathCost_split, RobustTwoOptWitness.pathCost_split]
  ring

theorem rotate_isTour (a b : V) (p q : List V)
    (h : IsTour a (p ++ b :: q)) :
    IsTour b (q ++ a :: p) := by
  classical
  have hd : (a :: (p ++ b :: q)).Nodup := List.nodup_cons.mpr ⟨h.2.1,h.1⟩
  have hp : (a :: (p ++ b :: q)).Perm (b :: (q ++ a :: p)) := by
    change ((a :: p) ++ (b :: q)).Perm ((b :: q) ++ (a :: p))
    exact List.perm_append_comm
  have hnd := hp.nodup_iff.mp hd
  obtain ⟨hno,hl⟩ := List.nodup_cons.mp hnd
  refine ⟨hl,hno,fun v => ?_⟩
  have hm : v ∈ a :: (p ++ b :: q) := List.mem_cons.mpr (h.2.2 v)
  exact List.mem_cons.mp (hp.mem_iff.mp hm)

/-- A new anchor gives the same cost for each cost table. -/
theorem reanchor (r a : V) {l : List V} (ht : IsTour a l) :
    ∃ m, IsTour r m ∧ ∀ c : V → V → ℝ,
      pathCost c r m r = pathCost c a l a := by
  rcases ht.2.2 r with h | h
  · subst r
    exact ⟨l, ht, fun _ ↦ rfl⟩
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem h
    refine ⟨q ++ a :: p, rotate_isTour a r p q ht, fun c ↦ ?_⟩
    exact (rotate_cost c a r p q).symm

/-- A bijection of the cities preserves the tour condition. -/
theorem isTour_map_equiv {W : Type*}
    (e : V ≃ W) {r : W} {l : List W} (h : IsTour r l) :
    IsTour (e.symm r) (l.map e.symm) := by
  refine ⟨h.1.map e.symm.injective, ?_, ?_⟩
  · intro hr
    obtain ⟨a, ha, har⟩ := List.mem_map.mp hr
    have : a = r := e.symm.injective har
    exact h.2.1 (this ▸ ha)
  · intro v
    rcases h.2.2 (e v) with hv | hv
    · left
      simpa using congrArg e.symm hv
    · right
      exact List.mem_map.mpr ⟨e v, hv, by simp⟩

private theorem improve_rotated (c : V → V → ℝ) (a b : V) (p q : List V)
    (h : IsTour a (p ++ b :: q))
    (hb : ∃ m, IsTour b m ∧ pathCost c b m b < pathCost c b (q ++ a :: p) b) :
    ∃ l, IsTour a l ∧ pathCost c a l a < pathCost c a (p ++ b :: q) a := by
  obtain ⟨m,hm,hcost⟩ := hb
  have hba : b ≠ a := by
    intro he; subst b; exact h.2.1 (by simp)
  obtain ⟨x,y,rfl⟩ := List.append_of_mem ((hm.2.2 a).resolve_left hba.symm)
  exact ⟨_,rotate_isTour b a x y hm,by
    rw [← rotate_cost c b a x y, rotate_cost c a b p q]; exact hcost⟩

/-- The arcs of the path from `a` through `l` to `z`, in traversal order. -/
def arcs (a : V) (l : List V) (z : V) : List (V × V) :=
  (a :: l).zip (l ++ [z])

@[simp] theorem arcs_nil (a z : V) : arcs a [] z = [(a,z)] := rfl

@[simp] theorem arcs_cons (a b z : V) (l : List V) :
    arcs a (b :: l) z = (a,b) :: arcs b l z := rfl

theorem arcs_split (a b z : V) (p q : List V) :
    arcs a (p ++ b :: q) z = arcs a p b ++ arcs b q z := by
  induction p generalizing a with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem arcs_nodup {r : V} {l : List V} (ht : IsTour r l) :
    ((arcs r l r).map Prod.fst).Nodup ∧ ((arcs r l r).map Prod.snd).Nodup := by
  unfold arcs
  rw [List.map_fst_zip (by simp), List.map_snd_zip (by simp), List.nodup_append_comm]
  exact ⟨List.nodup_cons.mpr ⟨ht.2.1, ht.1⟩, List.nodup_cons.mpr ⟨ht.2.1, ht.1⟩⟩

private theorem interior_arc {a x y z : V} {l : List V}
    (h : (x,y) ∈ arcs a l z) (hyz : y ≠ z) :
    ∃ p q, a :: l = p ++ x :: y :: q := by
  induction l generalizing a with
  | nil => simp [hyz] at h
  | cons b l ih =>
    rw [arcs_cons, List.mem_cons] at h
    rcases h with he | h
    · cases he
      exact ⟨[],l,rfl⟩
    · obtain ⟨p,q,he⟩ := ih h
      exact ⟨a :: p,q,congrArg (List.cons a) he⟩

/-- A strict 2-opt gain on two disjoint arcs decreases the tour cost for each anchor. -/
theorem improve_pair (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    {r a b x y : V} {l : List V} (ht : IsTour r l)
    (hab : (a,b) ∈ arcs r l r) (hxy : (x,y) ∈ arcs r l r)
    (hax : a ≠ x) (hbx : b ≠ x) (hay : a ≠ y)
    (gain : c a x + c b y < c a b + c x y) :
    ∃ l', IsTour r l' ∧ pathCost c r l' r < pathCost c r l r := by
  have start (t : List V) (h : IsTour a t)
      (h₁ : (a,b) ∈ arcs a t a) (h₂ : (x,y) ∈ arcs a t a) :
      ∃ t', IsTour a t' ∧ pathCost c a t' a < pathCost c a t a := by
    cases t with
    | nil => simp [Ne.symm hax] at h₂
    | cons v t =>
      have hv : (a,b) = (a,v) :=
        List.inj_on_of_nodup_map (arcs_nodup h).1 h₁ (by simp) rfl
      cases hv
      rw [arcs_cons, List.mem_cons] at h₂
      obtain ⟨p,q,he⟩ := interior_arc
        (h₂.resolve_left (fun e => hax (Prod.mk.inj e).1.symm)) hay.symm
      cases p with
      | nil => exact (hbx (List.cons.inj he).1).elim
      | cons _ p =>
        have := (List.cons.inj he).2
        subst t
        exact ⟨_, RobustTwoOptWitness.listExchange c hs a b x y p q h gain⟩
  by_cases hra : a = r
  · subst r
    exact start l ht hab hxy
  obtain ⟨p,q,rfl⟩ := List.append_of_mem ((ht.2.2 a).resolve_left hra)
  have perm : (arcs r (p ++ a :: q) r).Perm (arcs a (q ++ r :: p) a) := by
    rw [arcs_split, arcs_split a]
    exact List.perm_append_comm
  exact improve_rotated c r a p q ht
    (start _ (rotate_isTour r a p q ht) (perm.mem_iff.mp hab) (perm.mem_iff.mp hxy))

#print axioms rotate_cost
#print axioms improve_pair

end SelectedCutTours
