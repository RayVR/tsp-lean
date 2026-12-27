import FiveMarks.Shapes

/-!
# Six marks, with one mark free at each omission

There are fifteen partitions into pairs. Use two triples or
three pairs as local parts. In the second arrangement each
part has one auxiliary position.
-/

namespace RailBridge.SixMarks
open Finset

open FiveMarks

abbrev Labels := Fin 6 → Fin 3

def pair (t : Fin 15) (j : Fin 6) : Fin 3 :=
  if h : j.val < 5 then word t ⟨j.val,h⟩ else 2

def group (s : Fin 25) (j : Fin 6) : Fin 3 :=
  if h : j.val < 5 then part s ⟨j.val,h⟩ else if s.val < 10 then 1 else 2

def block (s : Fin 25) (i : Fin 3) := univ.filter fun j => group s j = i

theorem fits : ∀ s i, (block s i).card + (holes s i).card ≤ 3 := by decide +kernel

private theorem allowed : ∀ (s : Fin 25) (t : Fin 15),
    (∀ i j, group s i = group s j → pair t i = pair t j → i = j) → t ∈ tests s := by
  decide +kernel

private theorem check : ∀ (y : Labels),
    (∀ i, (univ.filter fun a => y a = i).card ≤ 2) →
    ∃ t, ∀ i j, y i = y j ↔ pair t i = pair t j := by
  decide +kernel

private theorem count {s : Fin 25} {y : Labels}
    (hi : ∀ i j, group s i = group s j → y i = y j → i = j)
    (hn : 10 ≤ s.val → ∀ j, y j ≠ group s j) (c : Fin 3) :
    (univ.filter fun a => y a = c).card ≤ 2 := by
  let b : Fin 3 := if s.val < 10 then 2 else c
  have hf : ∀ s : Fin 25, s.val < 10 → ∀ j, group s j ≠ 2 := by decide +kernel
  have ha (a) (he : a ∈ univ.filter fun a => y a = c) : group s a ∈ univ.erase b := by
    rw [mem_erase]
    refine ⟨?_,mem_univ _⟩
    dsimp only [b]
    split
    · exact hf s ‹_› a
    exact fun h => hn (by omega) a ((mem_filter.mp he).2.trans h.symm)
  have h := card_le_card_of_injOn (group s) ha (by
    intro i hh j hk e
    exact hi i j e ((mem_filter.mp hh).2.trans (mem_filter.mp hk).2.symm))
  exact h.trans (by simp)

theorem pattern {s : Fin 25} {y : Labels} {u : Fin 3 → Fin 3}
    (hu : Function.Injective u) (hy : ∀ i, Set.InjOn y (block s i))
    (hd : ∀ i, ∀ j ∈ block s i, ∀ k ∈ holes s i, y j ≠ u k) :
    ∃ t ∈ tests s, ∀ i j, y i = y j ↔ pair t i = pair t j := by
  let v := Equiv.ofBijective u ⟨hu,Finite.surjective_of_injective hu⟩
  have hi (i j) (he : group s i = group s j) (h : v.symm (y i) = v.symm (y j)) :
      i = j := hy (group s i) (by simp [block]) (by simp [block,he]) (v.symm.injective h)
  have hn (hs : 10 ≤ s.val) (j) : v.symm (y j) ≠ group s j :=
    fun he => hd (group s j) j (by simp [block]) (group s j) (by simp [holes,not_lt.mpr hs])
      (v.symm_apply_eq.mp he)
  obtain ⟨t,h⟩ := check (v.symm ∘ y) (count (s := s) hi hn)
  refine ⟨t,allowed s t ?_,fun i j => ?_⟩
  · exact fun i j he hh => hi i j he ((h i j).mpr hh)
  simpa using h i j

/-- Remove position d. Put its original partner last. -/
def keep : Fin 6 → Fin 5 → Fin 6 :=
  ![![2,3,4,5,1],
    ![2,3,4,5,0],
    ![0,1,4,5,3],
    ![0,1,4,5,2],
    ![0,1,2,3,5],
    ![0,1,2,3,4]]

theorem keep_spec : ∀ d, (∀ i j, keep d i = keep d j → i = j) ∧
    ∀ a, a ≠ d ↔ ∃ i, keep d i = a := by decide +kernel

/-- Each choice specifies the free position and a pattern on the other five.
The two choices free different ends of the omitted pair. -/
def options : Fin 15 → Fin 3 → List (Fin 6 × Fin 15) :=
  ![![[(0,0),(1,0)],[(2,0),(3,0)],[(4,0),(5,0)]],
    ![[(0,3),(1,3)],[(2,2),(4,2)],[(3,1),(5,1)]],
    ![[(0,6),(1,6)],[(3,2),(4,1)],[(2,1),(5,2)]],
    ![[(0,14),(2,14)],[(1,11),(3,11)],[(4,3),(5,3)]],
    ![[(0,13),(2,12)],[(1,10),(4,5)],[(3,9),(5,4)]],
    ![[(0,12),(2,13)],[(3,10),(4,4)],[(1,9),(5,5)]],
    ![[(0,11),(3,14)],[(1,14),(2,11)],[(4,6),(5,6)]],
    ![[(0,8),(3,12)],[(1,7),(4,8)],[(2,9),(5,7)]],
    ![[(0,5),(3,13)],[(2,10),(4,7)],[(1,4),(5,8)]],
    ![[(0,10),(4,12)],[(1,13),(2,5)],[(3,4),(5,9)]],
    ![[(0,7),(4,13)],[(1,8),(3,5)],[(2,4),(5,10)]],
    ![[(0,2),(4,14)],[(2,3),(3,3)],[(1,1),(5,11)]],
    ![[(1,12),(2,8)],[(3,7),(4,9)],[(0,9),(5,12)]],
    ![[(1,5),(3,8)],[(2,7),(4,10)],[(0,4),(5,13)]],
    ![[(1,2),(4,11)],[(2,6),(3,6)],[(0,1),(5,14)]]]

private def validChoice (t : Fin 15) (r : Fin 3) (u : Fin 6 × Fin 15) :=
  decide (pair t u.1 = r ∧ ∀ i j, pair t (keep u.1 i) = pair t (keep u.1 j) →
    word u.2 i = word u.2 j)

private theorem valid : ∀ t r, (options t r).all (validChoice t r) = true := by
  decide +kernel

theorem option_labels {t : Fin 15} {r : Fin 3} {d : Fin 6} {p : Fin 15}
    (h : (d,p) ∈ options t r) :
    pair t d = r ∧ ∀ i j, pair t (keep d i) = pair t (keep d j) → word p i = word p j :=
  of_decide_eq_true (List.all_eq_true.mp (valid t r) (d,p) h)

theorem covers : ∀ t i, ∃ j, pair t j = i := by decide +kernel

#print axioms pattern

end RailBridge.SixMarks
