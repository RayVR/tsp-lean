import PriceSplice
import FourComplements

/-!
# Binary traces on one side of a cut
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {u : V} {S : Finset V} {Y W Z A T L : Finset E} {p : E}

open scoped symmDiff

/-- Each edge keeps its index, even when several ends coincide. -/
def port (g : E → V × V) (S : Finset V) (e : E) : V :=
  if (g e).1 ∈ S then (g e).1 else (g e).2

/-- Active edges across the cut after deletion of the root. -/
def active (g : E → V × V) (u : V) (S : Finset V) (Y : Finset E) : Finset E :=
  (Y ∩ border g S).filter fun e => (g e).1 ≠ u ∧ (g e).2 ≠ u

/-- A binary label is constant on each local component. -/
def Flat (g : E → V × V) (u : V) (S : Finset V) (Y : Finset E) (f : V → Bool) : Prop :=
  ∀ e ∈ Y, (g e).1 ∈ S → (g e).2 ∈ S → (g e).1 ≠ u → (g e).2 ≠ u →
    f (g e).1 = f (g e).2

/-- The label at the anchor is false. The other true labels form the trace. -/
def Trace (g : E → V × V) (u : V) (S : Finset V) (Y A : Finset E) (p : E)
    (T : Finset E) : Prop :=
  T ⊆ A ∧ p ∉ T ∧ ∃ f, Flat g u S Y f ∧ ∀ e ∈ A, (e ∈ T ↔ f (port g S e) = true)

/-- A component without an active end would escape the trace test. -/
def Visible (g : E → V × V) (u : V) (S : Finset V) (Y A : Finset E) : Prop :=
  ∀ f, Flat g u S Y f → (∀ e ∈ A, f (port g S e) = false) →
    ∀ v ∈ S, v ≠ u → f v = false

omit [Fintype E] [DecidableEq E] in
theorem trace_empty : Trace g u S Y A p ∅ := by
  exact ⟨empty_subset _,by simp,fun _ => false,fun _ _ _ _ _ _ => rfl,by simp⟩

omit [Fintype E] in
theorem Trace.inter (ht : Trace g u S Y A p T) (hl : Trace g u S Y A p L) :
    Trace g u S Y A p (T ∩ L) := by
  obtain ⟨hs,hp,f,hf,he⟩ := ht
  obtain ⟨_,_,k,hk,hz⟩ := hl
  refine ⟨(inter_subset_left.trans hs),fun h => hp (mem_inter.mp h).1,
    fun i => f i && k i,?_,?_⟩
  · intro e hy ha hb h1 h2
    dsimp only
    rw [hf e hy ha hb h1 h2,hk e hy ha hb h1 h2]
  · intro e ha
    simp [he e ha,hz e ha]

omit [Fintype E] in
theorem Trace.xor (ht : Trace g u S Y A p T) (hl : Trace g u S Y A p L) :
    Trace g u S Y A p (T ∆ L) := by
  obtain ⟨hs,hp,f,hf,he⟩ := ht
  obtain ⟨hs',hp',k,hk,hz⟩ := hl
  refine ⟨?_,?_,fun i => f i ^^ k i,?_,?_⟩
  · intro e h
    rcases mem_symmDiff.mp h with h | h
    · exact hs h.1
    · exact hs' h.1
  · simp [mem_symmDiff,hp,hp']
  · intro e hy ha hb h1 h2
    dsimp only
    rw [hf e hy ha hb h1 h2,hk e hy ha hb h1 h2]
  · intro e ha
    dsimp only
    rw [mem_symmDiff,he e ha,hz e ha]
    cases f (port g S e) <;> cases k (port g S e) <;> decide

@[simp] theorem mem_active {e : E} : e ∈ active g u S Y ↔
    (e ∈ Y ∧ e ∈ border g S) ∧ (g e).1 ≠ u ∧ (g e).2 ≠ u := by
  simp only [active,mem_filter,mem_inter]

theorem visible_of_away (h : Away g u Y) (hp : p ∈ active g u S Y) :
    Visible g u S Y (active g u S Y) := by
  intro f hf hzero v hv hnu
  let k (i : V) := if i ∈ S then f i else false
  have hk : ∀ e ∈ Y, (g e).1 ≠ u → (g e).2 ≠ u → k (g e).1 = k (g e).2 := by
    intro e he h1 h2
    have hz := fun hb => hzero e (mem_active.mpr ⟨⟨he,hb⟩,h1,h2⟩)
    by_cases ha : (g e).1 ∈ S <;> by_cases hb : (g e).2 ∈ S
    · simpa [k,ha,hb] using hf e he ha hb h1 h2
    · simpa [k,ha,hb,port] using hz (by simp [ha,hb])
    · simpa [k,ha,hb,port] using (hz (by simp [ha,hb])).symm
    · simp [k,ha,hb]
  obtain ⟨⟨_,hb⟩,hn,hm⟩ := mem_active.mp hp
  by_cases ha : (g p).1 ∈ S
  · have hd : (g p).2 ∉ S := fun h2 => mem_border.mp hb (iff_of_true ha h2)
    simpa [k,hv,hd] using h k hk v _ hnu hm
  · simpa [k,hv,ha] using h k hk v _ hnu hn

theorem active_compl [Fintype V] :
    active g u Sᶜ Y = active g u S Y := by
  ext e
  simp only [mem_active,mem_border,mem_compl,not_iff_not]

/-- A shared nonempty trace is exactly an obstruction to connectivity. -/
theorem away_iff_trace [Fintype V]
    (hin : ∀ e ∈ inside g S, e ∈ Z ↔ e ∈ Y)
    (hout : ∀ e ∈ inside g Sᶜ, e ∈ Z ↔ e ∈ W)
    (ha : active g u S Z = A) (hp : p ∈ A)
    (hv : Visible g u S Y A) (hw : Visible g u Sᶜ W A) :
    Away g u Z ↔ ∀ T, Trace g u S Y A p T → Trace g u Sᶜ W A p T → T = ∅ := by
  constructor
  · rintro h T ⟨hs,hp',f,hf,he⟩ ⟨_,_,k,hk,hz⟩
    let l (v : V) := if v ∈ S then f v else k v
    have hl : ∀ e ∈ Z, (g e).1 ≠ u → (g e).2 ≠ u → l (g e).1 = l (g e).2 := by
      intro e hZ h1 h2
      have eq (hB : e ∈ border g S) : f (port g S e) = k (port g Sᶜ e) := by
        have a : e ∈ A := by rw [← ha]; exact mem_active.mpr ⟨⟨hZ,hB⟩,h1,h2⟩
        exact Bool.eq_iff_iff.mpr ((he e a).symm.trans (hz e a))
      by_cases a : (g e).1 ∈ S <;> by_cases b : (g e).2 ∈ S
      · simpa [l,a,b] using hf e ((hin e (by simp [a,b])).mp hZ) a b h1 h2
      · simpa [l,port,a,b] using eq (by simp [a,b])
      · simpa [l,port,a,b] using (eq (by simp [a,b])).symm
      · simpa [l,a,b] using hk e ((hout e (by simp [a,b])).mp hZ)
          (mem_compl.mpr a) (mem_compl.mpr b) h1 h2
    have endpt (e : E) (hE : e ∈ A) :
        port g S e ≠ u ∧ l (port g S e) = f (port g S e) := by
      rw [← ha] at hE
      obtain ⟨⟨_,hb⟩,h1,h2⟩ := mem_active.mp hE
      by_cases a : (g e).1 ∈ S
      · simp [port,a,l,h1]
      · have b : (g e).2 ∈ S := by simpa [a] using mem_border.mp hb
        simp [port,a,b,l,h2]
    refine Finset.eq_empty_iff_forall_not_mem.mpr fun e he' => hp' ((he p hp).mpr ?_)
    have eq := h l hl _ _ (endpt p hp).1 (endpt e (hs he')).1
    rw [(endpt p hp).2,(endpt e (hs he')).2] at eq
    exact eq.trans ((he e (hs he')).mp he')
  · intro h f hf v w h1 h2
    let l (i : V) := f i ^^ f (port g S p)
    let T := A.filter fun e => l (port g S e)
    have eq (e) (he : e ∈ A) : l (port g S e) = l (port g Sᶜ e) := by
      rw [← ha] at he
      obtain ⟨⟨hy,_⟩,hn,hm⟩ := mem_active.mp he
      by_cases a : (g e).1 ∈ S <;> simp [port,a,l,hf e hy hn hm]
    have hi : Flat g u S Y l := by
      intro e hy a b hn hm
      simp [l,hf e ((hin e (by simp [a,b])).mpr hy) hn hm]
    have ho : Flat g u Sᶜ W l := by
      intro e hy a b hn hm
      simp [l,hf e ((hout e (mem_inside.mpr ⟨a,b⟩)).mpr hy) hn hm]
    have hT : p ∉ T := by simp [T,l]
    have hzero := h T ⟨filter_subset _ _,hT,l,hi,fun e he => by simp [T,he]⟩
      ⟨filter_subset _ _,hT,l,ho,fun e he => by simp [T,he,eq e he]⟩
    have hz (e) (he : e ∈ A) : l (port g S e) = false := by
      have : e ∉ T := by simp [hzero]
      simpa [T,he] using this
    have all (i) (hnu : i ≠ u) : l i = false := by
      by_cases a : i ∈ S
      · exact hv l hi hz i a hnu
      · exact hw l ho (fun e he => (eq e he).symm.trans (hz e he)) i (mem_compl.mpr a) hnu
    simpa [l] using (all v h1).trans (all w h2).symm

#print axioms away_iff_trace

end
end RailBridge.ShorePrice
