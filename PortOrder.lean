import ParityMetric

/-!
# Pairs of spokes

A row gives the outer endpoints of four spokes. Equal entries are possible.
The first two spokes give a red link. The last two give a blue link.
-/

namespace RailBridge.Uniform.FourPorts

open Finset

variable {V I : Type}

def Reorders (p q : I → Fin 4 → V) : Prop :=
  ∀ i, ∃ σ : Equiv.Perm (Fin 4), ∀ j, q i j = p i (σ j)

def EvenTips [Fintype I] (p : I → Fin 4 → V) : Prop :=
  ∀ f : V → ZMod 2, ∑ i, ∑ j, f (p i j) = 0

def Follows {J : Type} (p : I → Fin 4 → V) (a b : V → J) : Prop :=
  ∀ i, a (p i 0) = a (p i 1) ∧ b (p i 2) = b (p i 3)

def Whole {J : Type} (p : I → Fin 4 → V) (f : V → J) : Prop :=
  ∀ i j k, f (p i j) = f (p i k)

/-- The links preserve the components of the initial stars. -/
def Preserves (p : I → Fin 4 → V) : Prop :=
  ∀ f : V → Bool, Follows p f f → Whole p f

def Splits (p : I → Fin 4 → V) (S : Finset V) : Prop :=
  ∃ i j k, p i j ∈ S ∧ p i k ∉ S

def Represents [DecidableEq V] (p : I → Fin 4 → V) (U S : Finset V) : Prop :=
  ∃ a b : V → ℤ, Follows p a b ∧ ∀ v ∈ U, a v + b v = if v ∈ S then 1 else 0

def Closed (p : I → Fin 4 → V) (U : Finset V) : Prop :=
  ∀ i j k, p i j ∈ U → p i k ∈ U

theorem Reorders.refl (p : I → Fin 4 → V) : Reorders p p :=
  fun _ => ⟨Equiv.refl _, fun _ => rfl⟩

variable {p q t : I → Fin 4 → V}

theorem Reorders.symm (h : Reorders p q) : Reorders q p := by
  intro i
  obtain ⟨σ, hσ⟩ := h i
  exact ⟨σ.symm, fun j => by rw [hσ, Equiv.apply_symm_apply]⟩

theorem Reorders.trans (h : Reorders p q) (h' : Reorders q t) : Reorders p t := by
  intro i
  obtain ⟨σ, hσ⟩ := h i
  obtain ⟨τ, hτ⟩ := h' i
  exact ⟨τ.trans σ, fun j => (hτ j).trans (hσ (τ j))⟩

theorem Reorders.even [Fintype I] (h : Reorders p q) (hp : EvenTips p) : EvenTips q := by
  intro f
  rw [← hp f]
  apply sum_congr rfl
  intro i _
  obtain ⟨σ, hσ⟩ := h i
  simp_rw [hσ]
  exact Equiv.sum_comp σ (fun j => f (p i j))

theorem Reorders.closed (h : Reorders p q) {U : Finset V} (hu : Closed p U) : Closed q U := by
  intro i j k
  obtain ⟨σ, hσ⟩ := h i
  rw [hσ, hσ]
  exact hu i _ _

theorem Reorders.splits (h : Reorders p q) {S : Finset V} (hs : Splits p S) : Splits q S := by
  obtain ⟨i, j, k, hj, hk⟩ := hs
  obtain ⟨σ, hσ⟩ := h.symm i
  rw [hσ] at hj hk
  exact ⟨i, σ j, σ k, hj, hk⟩

theorem Preserves.closed [DecidableEq V] (h : Preserves p) {U : Finset V}
    (hu : ∀ i, (p i 0 ∈ U ↔ p i 1 ∈ U) ∧ (p i 2 ∈ U ↔ p i 3 ∈ U)) : Closed p U := by
  have hw := h (fun x => decide (x ∈ U)) (fun i =>
    ⟨decide_eq_decide.mpr (hu i).1, decide_eq_decide.mpr (hu i).2⟩)
  exact fun i j k => (decide_eq_decide.mp (hw i j k)).mp

end RailBridge.Uniform.FourPorts

/-!
# Splice port orders on a closed set

Two link families that reorder `p` join on a closed set `U` to make one family.
The new family equals `q` on `U` and equals `t` on the complement of `U`.
If the new family represents `S` on a subset of `U`, then `q` also represents `S` on that subset.
-/

namespace RailBridge.Uniform.FourPorts

open Finset

variable {V I : Type}
variable [DecidableEq V] {p q t : I → Fin 4 → V} {U : Finset V}

theorem port_component [Fintype V] (p : I → Fin 4 → V) (v : V) :
    ∃ U : Finset V, v ∈ U ∧ Closed p U ∧
      ∀ W : Finset V, Closed p W → (W ∩ U).Nonempty → U ⊆ W := by
  classical
  refine ⟨univ.filter (fun x => ∀ W : Finset V, Closed p W → (x ∈ W ↔ v ∈ W)), ?_, ?_, ?_⟩
  · simp
  · intro i j k hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    intro W hW
    exact ⟨fun hk => (hj W hW).mp (hW i k j hk), fun hv => hW i j k ((hj W hW).mpr hv)⟩
  · rintro W hW ⟨w, hw⟩ x hx
    rw [mem_inter, mem_filter] at hw
    rw [mem_filter] at hx
    exact (hx.2 W hW).mpr ((hw.2.2 W hW).mp hw.1)

omit [DecidableEq V] in
private lemma reorders_mem_iff {r : I → Fin 4 → V}
    (hr : Reorders p r) (hu : Closed p U) (i : I) (j : Fin 4) :
    r i j ∈ U ↔ p i 0 ∈ U := by
  obtain ⟨σ, hσ⟩ := hr i
  rw [hσ j]
  exact ⟨hu i (σ j) 0, hu i 0 (σ j)⟩

omit [DecidableEq V] in
private lemma follows_restrict {J : Type} (P : V → Prop) [DecidablePred P]
    {r s : I → Fin 4 → V} {a b : V → J} (z : J)
    (hr : ∀ i j, P (r i j) ↔ P (p i 0))
    (hs : ∀ i j, P (s i j) ↔ P (p i 0))
    (he : ∀ i, P (p i 0) → s i = r i)
    (hab : Follows s a b) :
    Follows r (fun v => if P v then a v else z) (fun v => if P v then b v else z) := by
  intro i
  by_cases hi : P (p i 0)
  · rw [← he i hi]
    have h0 := (hs i 0).mpr hi
    have h1 := (hs i 1).mpr hi
    have h2 := (hs i 2).mpr hi
    have h3 := (hs i 3).mpr hi
    simpa [h0, h1, h2, h3] using hab i
  · have h0 := mt (hr i 0).mp hi
    have h1 := mt (hr i 1).mp hi
    have h2 := mt (hr i 2).mp hi
    have h3 := mt (hr i 3).mp hi
    simp [h0, h1, h2, h3]

omit [DecidableEq V] in
private lemma whole_on (P : V → Prop) [DecidablePred P]
    {r s : I → Fin 4 → V} {f : V → Bool}
    (hr : ∀ i j, P (r i j) ↔ P (p i 0))
    (hs : ∀ i j, P (s i j) ↔ P (p i 0))
    (he : ∀ i, P (p i 0) → s i = r i)
    (cr : Preserves r) (hf : Follows s f f)
    {i : I} (hi : P (p i 0)) (j k : Fin 4) :
    f (s i j) = f (s i k) := by
  have hw := cr _ (follows_restrict (p := p) P false hr hs he hf) i j k
  have hj := (hr i j).mpr hi
  have hk := (hr i k).mpr hi
  simpa [he i hi, hj, hk] using hw

theorem splice_links (hq : Reorders p q) (ht : Reorders p t)
    (cq : Preserves q) (ct : Preserves t) (hu : Closed p U) :
    ∃ s, Reorders p s ∧ Preserves s ∧ (∀ i, p i 0 ∈ U → s i = q i) ∧
      (∀ i, p i 0 ∉ U → s i = t i) := by
  let s : I → Fin 4 → V := fun i => if p i 0 ∈ U then q i else t i
  have hs_q : ∀ i, p i 0 ∈ U → s i = q i := fun i hi => if_pos hi
  have hs_t : ∀ i, p i 0 ∉ U → s i = t i := fun i hi => if_neg hi
  have hrs : Reorders p s := by
    intro i
    by_cases hi : p i 0 ∈ U
    · simpa [s, hi] using hq i
    · simpa [s, hi] using ht i
  refine ⟨s, hrs, ?_, hs_q, hs_t⟩
  intro f hf i j k
  by_cases hi : p i 0 ∈ U
  · exact whole_on (· ∈ U) (reorders_mem_iff hq hu) (reorders_mem_iff hrs hu) hs_q cq hf hi j k
  · exact whole_on (· ∉ U) (fun i j => (reorders_mem_iff ht hu i j).not)
      (fun i j => (reorders_mem_iff hrs hu i j).not) hs_t ct hf hi j k

theorem splice_values {s : I → Fin 4 → V} (hq : Reorders p q)
    (hs : Reorders p s) (hu : Closed p U)
    (he : ∀ i, p i 0 ∈ U → s i = q i)
    {W S : Finset V} (hw : W ⊆ U) (h : Represents s W S) :
    Represents q W S := by
  obtain ⟨a, b, hab, hsum⟩ := h
  refine ⟨fun v => if v ∈ U then a v else 0, fun v => if v ∈ U then b v else 0,
    follows_restrict (· ∈ U) 0 (reorders_mem_iff hq hu) (reorders_mem_iff hs hu) he hab,
    fun v hv => ?_⟩
  simpa [hw hv] using hsum v hv

#print axioms port_component
#print axioms splice_links
#print axioms splice_values

end RailBridge.Uniform.FourPorts
