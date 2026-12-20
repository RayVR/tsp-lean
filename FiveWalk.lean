import FivePorts
import GapAttach

/-!
# The two passages through a pentagon

Start the indices at the doubled rail.
The first choice uses sides 4, 0 and 2. The other uses sides 1 and 3.
In the second choice a doubled side at one end can connect the doubled rail.
-/

namespace CircuitSwitch

open Finset RailBridge

variable {I E : Type} {q : (I × Fin 5) ≃ (E × Bool)} {M : Finset E}

def tags (q : (I × Fin 5) ≃ (E × Bool)) (z : I × Fin 5) : E × E :=
  ((q z).1, (q (z.1,z.2+1)).1)

def passage (b : Bool) : Finset (Fin 5) :=
  if b then {1,3} else {0,2,4}

variable [Fintype I]

def sides (d : I → Bool) : Finset (I × Fin 5) :=
  univ.filter fun z => z.2 ∈ passage (d z.1)

theorem side_sum {A : Type} [AddCommMonoid A] (d : I → Bool) (w : I × Fin 5 → A) :
    (∑ z ∈ sides d, w z) = ∑ i, ∑ k ∈ passage (d i), w (i,k) := by
  rw [sides,sum_filter,Fintype.sum_prod_type]
  simp [sum_ite_mem]

private theorem parity_at (f : Fin 5 → ZMod 2) (b : Bool) :
    (∑ k ∈ passage b, (f k + f (k+1))) = ∑ k, f (step k) := by
  rw [Fin.sum_univ_four]
  change _ = f 1 + f 2 + f 3 + f 4
  have hz : f 0 + f 0 = 0 := (show ∀ z : ZMod 2, z + z = 0 by decide) _
  cases b <;> simp [passage,show (4 : Fin 5) + 1 = 0 by decide]
  · rw [show f 0 + f 1 + (f 2 + f 3 + (f 4 + f 0)) =
        f 0 + f 0 + (f 1 + f 2 + f 3 + f 4) by ac_rfl, hz,zero_add]
  · ac_rfl

theorem Marked.side_parity [Fintype E] [DecidableEq E] (hm : Marked q M)
    (d : I → Bool) (f : E × Bool → ZMod 2) :
    (∑ z ∈ sides d, (f (q z) + f (q (z.1,z.2+1)))) =
      ∑ e ∈ Mᶜ, (f (e,false) + f (e,true)) := by
  rw [side_sum,← hm.sum_active f]
  exact sum_congr rfl fun i _ => parity_at (fun k => f (q (i,k))) (d i)

/-- A cut that misses all the selected sides respects each pair. -/
theorem pairs_of_sides {d : I → Bool} {g : E → Bool}
    (hs : ∀ z ∈ sides d, g (tags q z).1 = g (tags q z).2) (i : I) :
    Pairs (d i) (g ∘ active q i) := by
  have h (k) (hk : k ∈ passage (d i)) : g (q (i,k)).1 = g (q (i,k+1)).1 :=
    hs (i,k) (mem_filter.mpr ⟨mem_univ _,hk⟩)
  cases hb : d i
  · refine ⟨?_,h 2 (by simp [hb,passage])⟩
    exact (h 0 (by simp [hb,passage])).symm.trans (h 4 (by simp [hb,passage])).symm
  · exact ⟨h 1 (by simp [hb,passage]),h 3 (by simp [hb,passage])⟩

/-- A doubled rail has one designated end.
The walk must use a side at port zero at this end. -/
theorem Marked.connected [DecidableEq I] (hm : Marked q M) {d : I → Bool}
    (b : Bool) (F : Finset (I × Fin 5))
    (hd : ∀ g : E → Bool, (∀ i, Pairs (d i) (g ∘ active q i)) →
      (∀ z ∈ sides d ∪ F, g (tags q z).1 = g (tags q z).2) →
      ∀ i j k l, g (active q i k) = g (active q j l))
    (hf : ∀ i, (q (i,0)).2 = b → d i = true → (i,0) ∈ F ∨ (i,4) ∈ F) :
    Connected (tags q) (sides d ∪ F) := by
  intro g hg u v
  have hs := fun z hz => hg z (mem_union_left F (show z ∈ sides d from hz))
  have hc := hd g (pairs_of_sides hs) hg
  have hr (e : E) : ∃ i k, g e = g (active q i k) := by
    by_cases he : e ∈ M
    · obtain ⟨i,hi⟩ := hm.site e b he
      have hx : (i,(0 : Fin 5)) ∈ sides d ∪ F ∨ (i,(4 : Fin 5)) ∈ sides d ∪ F := by
        cases hh : d i with
        | false => exact .inl (mem_union_left F (by simp [sides,passage,hh]))
        | true =>
          exact (hf i (congrArg Prod.snd hi) hh).imp (mem_union_right _) (mem_union_right _)
      rw [← show (q (i,0)).1 = e from congrArg Prod.fst hi]
      rcases hx with h | h
      · exact ⟨i,0,hg _ h⟩
      · exact ⟨i,3,(hg _ h).symm⟩
    · obtain ⟨i,k,hik⟩ := hm.single e b he
      exact ⟨i,k,congrArg g (congrArg Prod.fst hik.symm)⟩
  obtain ⟨i,k,hi⟩ := hr u
  obtain ⟨j,l,hj⟩ := hr v
  exact hi.trans ((hc i j k l).trans hj.symm)

#print axioms Marked.side_parity
#print axioms pairs_of_sides
#print axioms Marked.connected

end CircuitSwitch

/-!
## The cost to connect doubled rails

Use a common end index for the doubled rails. A bridge connects at each end.
If a passage omits a required end, add two copies of the cheaper adjacent side.
-/

namespace CircuitSwitch

open Finset RailBridge

variable {I E : Type} [Fintype I]

private theorem side_cost (d : I → Bool) (w : I × Fin 5 → ℝ) :
    (∑ z ∈ sides d, w z) + (∑ i, if d i then fee (fun k => w (i,k)) 0 else 0) =
      ∑ i, price (fun k => w (i,k)) 0 (d i) := by
  rw [side_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases d i <;> simp [passage,price]
  ring

variable {q : (I × Fin 5) ≃ (E × Bool)} {M : Finset E} [DecidableEq I]

/-- The active port on the cheaper side of port zero. -/
noncomputable def adjacent_port (s : Fin 5 → ℝ) : Fin 4 :=
  if s 4 ≤ s 0 then 3 else 0

/-- Sites in T connect to the doubled rail for each choice of the common end. -/
theorem Marked.attach (hm : Marked q M) {d : I → Bool}
    (w : I × Fin 5 → ℝ) (T : Finset I)
    (hd : ∀ g : E → Bool, (∀ i, Pairs (d i) (g ∘ active q i)) →
      (∀ i ∈ T, g (q (i,0)).1 = g (active q i (adjacent_port (fun k => w (i,k))))) →
      ∀ i j k l, g (active q i k) = g (active q j l)) :
    ∃ F, Connected (tags q) (sides d ∪ F) ∧
      (∑ z ∈ sides d, w z) + 2 * (∑ z ∈ F, w z) ≤
        (∑ i, price (fun k => w (i,k)) 0 (d i)) +
          ∑ i ∈ T, if d i then fee (fun k => w (i,k)) 0 else 0 := by
  let a := fun i => (q (i,0)).2
  let c := fun i => fee (fun k => w (i,k)) 0
  let cost i := if d i then c i else 0
  obtain ⟨b,hb⟩ := Gaps.choose_end a (fun i => if i ∈ T then 0 else cost i)
  let t := fun i => if w (i,4) ≤ w (i,0) then (4 : Fin 5) else 0
  let f := fun i => (i,t i)
  let U := univ.filter fun i => (a i = b ∨ i ∈ T) ∧ d i = true
  refine ⟨U.image f,hm.connected b _ ?_ ?_,?_⟩
  · intro g hp hg
    apply hd g hp
    intro i hi
    have hx : f i ∈ sides d ∪ U.image f := by
      cases e : d i with
      | true => exact mem_union_right _ (mem_image_of_mem f (mem_filter.mpr
          ⟨mem_univ i, Or.inr hi, e⟩))
      | false =>
        refine mem_union_left _ ?_
        unfold f t
        split <;> simp [sides, passage, e]
    have h := hg (f i) hx
    by_cases hh : w (i,4) ≤ w (i,0)
    · simp only [f,t,hh,↓reduceIte,tags,show (4 + 1 : Fin 5) = 0 by decide] at h
      rw [adjacent_port, if_pos hh]
      exact h.symm
    · simp only [f,t,hh,↓reduceIte,tags] at h
      rw [adjacent_port, if_neg hh]
      exact h
  · intro i hi he
    have hi' : f i ∈ U.image f := mem_image_of_mem f
      (mem_filter.mpr ⟨mem_univ _,Or.inl hi,he⟩)
    unfold f t at hi'
    split at hi'
    · exact .inr hi'
    · exact .inl hi'
  have hw (i) : w (f i) = c i := by
    simp [f,t,c,fee,min_def,apply_ite (fun k => w (i,k))]
  have heq : (∑ z ∈ U.image f, w z) = (∑ i ∈ T, cost i) +
      ∑ i, if a i = b then (if i ∈ T then 0 else cost i) else 0 := by
    rw [sum_image (show Set.InjOn f U from fun _ _ _ _ h => congrArg Prod.fst h)]
    simp only [U, sum_filter, hw]
    rw [show (∑ i ∈ T, cost i) = ∑ i, if i ∈ T then cost i else 0 by
      rw [sum_ite_mem, univ_inter], ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ T <;> by_cases ha : a i = b <;> simp [hi,ha,cost]
  have hsplit : (∑ i, if i ∈ T then 0 else cost i) + ∑ i ∈ T, cost i = ∑ i, cost i := by
    rw [show (∑ i ∈ T, cost i) = ∑ i, if i ∈ T then cost i else 0 by
      rw [sum_ite_mem, univ_inter], ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp
  rw [heq, ← side_cost]
  change _ ≤ (∑ z ∈ sides d, w z) + (∑ i, cost i) + ∑ i ∈ T, cost i
  linarith only [hb, hsplit]

theorem Marked.switches [Nonempty I] [Fintype E] (hm : Marked q M)
    (hs : Protected (active q)) (w : I × Fin 5 → ℝ) :
    ∃ d F, Connected (tags q) (sides d ∪ F) ∧
      (∑ z ∈ sides d, w z) + 2 * (∑ z ∈ F, w z) ≤
        ∑ i, charge (price (fun k => w (i,k)) 0 false) (price (fun k => w (i,k)) 0 true) := by
  obtain ⟨d,hd,hc⟩ := hs.connect hm.parity (fun i => price (fun k => w (i,k)) 0)
  obtain ⟨F,hF,hp⟩ := hm.attach (d := d) w ∅ (fun g hg _ => hd g hg)
  rw [sum_empty,add_zero] at hp
  exact ⟨d,F,hF,hp.trans hc⟩

#print axioms Marked.attach
#print axioms Marked.switches

end CircuitSwitch
