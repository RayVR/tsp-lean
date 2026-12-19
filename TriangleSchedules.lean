import StrictScheduledEvent
import DoubleRepair
import MatchedCutFour

/-!
# Serial and simultaneous changes on matched paths

Each matched path has one change at each end and one for each step.
Each copy must stay connected after deletion of all changed paths.
In a cubic graph of edge connectivity three, two disjoint sets suffice
to connect the unmatched cycles.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}
  {L : I → ℕ} {N : ℕ}

/-- Each event has the same frequency. The remaining paths connect all caps. -/
def HasSchedule (R : Equiv.Perm (I × Bool)) (L : I → ℕ) (D : Finset I) (N t : ℕ) : Prop :=
  ∃ σ : Fin N → I → Option (StrictEvent L),
    (∀ s i z, σ s i = some z → z.edge ∈ D) ∧
    (∀ z : StrictEvent L, z.edge ∈ D → (univ.filter fun s => σ s z.edge = some z).card = t) ∧
    ∀ s (f : I × Bool → Bool), (∀ p, f p = f (R p)) →
      (∀ i, (∀ z, σ s i = some z → z.edge ≠ i) → f (i,false) = f (i,true)) →
      ∀ p q, f p = f q

theorem serial_schedule (D : Finset I) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)
    (hN : (∑ i ∈ D, L i) + 2 * D.card ≤ N) :
    HasSchedule R L D N 1 := by
  obtain ⟨slot⟩ := exists_strict_event_schedule L D N hN
  refine ⟨fun s _ => scheduledEvent slot s,fun s _ => scheduledEvent_valid slot s,?_,?_⟩
  · intro z hz
    exact scheduledEvent_card slot z (by simp [strictEvents,hz])
  intro s f hc hr p q
  cases h : scheduledEvent slot s with
  | none =>
    apply connected_except_port R hR h4 p f _ (fun u _ _ => hc u) (.inl (hc p)) p q
    intro i _
    apply hr
    simp [h]
  | some z =>
    let w := (z.edge,false)
    apply connected_except_port R hR h4 w f _ (fun u _ _ => hc u) (.inl (hc w)) p q
    intro i hi
    apply hr
    intro v hv
    have hz : z = v := Option.some.inj (h.symm.trans hv)
    subst v
    exact Ne.symm hi

/-- Divide the copies into blocks. In a block, each active rail has one change
for each step and one for each end. The other rails keep the caps connected. -/
theorem block_schedule {A : Type} [Fintype A] {t : ℕ}
    (D : Finset I) (active : A → I → Bool)
    (hcount : ∀ i ∈ D, (univ.filter fun a => active a i).card = t)
    (hjoin : ∀ a (f : I × Bool → Bool), (∀ p, f p = f (R p)) →
      (∀ i, i ∉ D → f (i,false) = f (i,true)) →
      (∀ i, active a i = false → f (i,false) = f (i,true)) → ∀ p q, f p = f q)
    (hN : ∀ i, L i + 2 ≤ N) :
    HasSchedule R L D (Fintype.card A * N) t := by
  classical
  let slot := fun i => Classical.choice
    (exists_strict_event_schedule L {i} N (by simpa using hN i))
  let e : Fin (Fintype.card A * N) ≃ A × Fin N :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod])
  let σ := fun s i => if i ∈ D ∧ active (e s).1 i
    then scheduledEvent (slot i) (e s).2 else none
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro s i z hz
    unfold σ at hz
    split at hz
    next hi =>
      have he := scheduledEvent_valid (slot i) (e s).2 z hz
      rw [mem_singleton.mp he]
      exact hi.1
    next => contradiction
  · intro z hz
    let i := z.edge
    have hi : i ∈ D := hz
    let F := fun js : A × Fin N => if active js.1 i then
      (if scheduledEvent (slot i) js.2 = some z then 1 else 0 : ℕ) else 0
    have hu := scheduledEvent_card (slot i) z (by simp [strictEvents,i])
    calc
      _ = ∑ s, F (e s) := by
        rw [card_filter]
        refine sum_congr rfl fun s _ => ?_
        change (if σ s i = some z then 1 else 0) = _
        cases ha : active (e s).1 i <;> simp [σ,F,hi,ha]
      _ = ∑ a : A, if active a i then 1 else 0 := by
        rw [e.sum_comp F, Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ => ?_
        cases h : active a i <;> simp [F,h,hu]
      _ = t := by simpa only [card_filter] using hcount i hi
  intro s f hc hr
  apply hjoin (e s).1 f hc
  · intro i hi
    apply hr
    simp [σ,hi]
  intro i hi
  apply hr
  simp [σ,hi]

/-- Each path has a time for each change in its color.
The other color retains the paths necessary for connectivity. -/
theorem parallel_schedule [Nonempty I] (D : Finset I)
    (hcut : ∀ f : I × Bool → Bool, PathSubtour.Nonconstant f →
      (∀ p, f p = f (R p)) →
      (∀ i, i ∉ D → f (i,false) = f (i,true)) →
      4 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hN : ∀ i, L i + 2 ≤ N) :
    HasSchedule R L D (2 * N) 1 := by
  obtain ⟨a,ha⟩ := matched_rail_double_repair R D hcut
  have hc (i) (_ : i ∈ D) :
      (univ.filter fun b => decide (a i = b) = true).card = 1 := by
    cases a i <;> decide
  have h := block_schedule (R := R) D (fun b i => decide (a i = b)) hc
    (fun b f hfix hout hrest =>
      ha b f hfix hout fun i hi => hrest i (by simp [hi])) hN
  simpa using h

/-- If each matching edge suffices for connectivity, keep each edge in turn.
Each other matched path has one change for each step and one for each end. -/
theorem retain_one_schedule (D : Finset I)
    (hconn : ∀ i ∈ D, ∀ f : I × Bool → Bool, (∀ p, f p = f (R p)) →
      (∀ j, j ∉ D → f (j,false) = f (j,true)) → f (i,false) = f (i,true) →
      ∀ p q, f p = f q)
    (hN : ∀ i, L i + 2 ≤ N) :
    HasSchedule R L D (D.card * N) (D.card - 1) := by
  have hc (i) (hi : i ∈ D) :
      (univ.filter fun b : D => decide (b.val ≠ i) = true).card = D.card - 1 := by
    have he : (univ.filter fun b : D => decide (b.val ≠ i) = true) =
        univ.erase ⟨i,hi⟩ := by
      ext b
      simp [Subtype.ext_iff]
    rw [he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_coe]
  have h := block_schedule (R := R) D (fun b : D => fun i => decide (b.val ≠ i)) hc
    (fun b f hfix hout hrest => hconn b.val b.property f hfix hout (hrest b.val (by simp))) hN
  simpa only [Fintype.card_coe] using h

/-- A connected complement permits simultaneous changes on all matched paths. -/
theorem full_schedule (D : Finset I)
    (hconn : ∀ f : I × Bool → Bool, (∀ p, f p = f (R p)) →
      (∀ j, j ∉ D → f (j,false) = f (j,true)) → ∀ p q, f p = f q)
    (hN : ∀ i, L i + 2 ≤ N) :
    HasSchedule R L D N 1 := by
  simpa using block_schedule (R := R) (t := 1) D (fun _ : Unit => fun _ => true)
    (by simp) (fun _ f hfix hout _ => hconn f hfix hout) hN

#print axioms retain_one_schedule
#print axioms full_schedule
#print axioms block_schedule
#print axioms serial_schedule
#print axioms parallel_schedule

end

end RailBridge.Subdivision
