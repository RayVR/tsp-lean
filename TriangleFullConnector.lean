import TriangleParity

/-!
# Active ports in a triangle expansion

The positive cap incidences select an invariant set of active ports.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}

/-- A port is active when its cap triangle has a positive incidence. -/
def activePorts (R : Equiv.Perm (I × Bool))
    (f : City I n → City I n → ℕ) : Finset (I × Bool) :=
  univ.filter fun p =>
    0 < railCapCount R f p ∨
    0 < railCapCount R f (R p) ∨
    0 < railCapCount R f (R (R p))

theorem activePorts_mem {f : City I n → City I n → ℕ}
    (p : I × Bool) :
    p ∈ activePorts R f ↔
      0 < railCapCount R f p ∨
      0 < railCapCount R f (R p) ∨
      0 < railCapCount R f (R (R p)) := by
  simp [activePorts]

/-- Rotation preserves the set of active ports. -/
theorem activePorts_rotate {f : City I n → City I n → ℕ}
    (htri : ∀ p, R (R (R p)) = p) (p : I × Bool) :
    R p ∈ activePorts R f ↔ p ∈ activePorts R f := by
  simp only [activePorts_mem, htri]
  constructor <;> tauto

omit [Fintype I] in
private theorem rail_has_cap {f : City I n → City I n → ℕ}
    (hl : ∀ i, LocalRailBound R f i) (i : I) :
    0 < railCapCount R f (i, false) ∨
      0 < railCapCount R f (i, true) := by
  by_contra! h
  have ha : railCapCount R f (i, false) = 0 := Nat.eq_zero_of_le_zero h.1
  have hb : railCapCount R f (i, true) = 0 := Nat.eq_zero_of_le_zero h.2
  have hz := (hl i).2.2.1 (Sum.inr false) (Sum.inr true)
  have hf : triangleCount (railStepCount f i)
      (railCapCount R f (i, false)) (railCapCount R f (i, true))
      (Sum.inr false) = 0 := by simp [triangleCount, ha]
  have ht : triangleCount (railStepCount f i)
      (railCapCount R f (i, false)) (railCapCount R f (i, true))
      (Sum.inr true) = 0 := by simp [triangleCount, hb]
  have he := Sum.inr.inj (hz hf ht)
  exact Bool.false_ne_true he

/-- Each rail has an active end. -/
theorem activePorts_rail {f : City I n → City I n → ℕ}
    (hl : ∀ i, LocalRailBound R f i) (i : I) :
    (i, false) ∈ activePorts R f ∨ (i, true) ∈ activePorts R f := by
  rcases rail_has_cap hl i with h | h
  · exact Or.inl ((activePorts_mem _).2 (Or.inl h))
  · exact Or.inr ((activePorts_mem _).2 (Or.inl h))

/-- The active-port set is nonempty. -/
theorem activePorts_nonempty
    (hsize : 3 ≤ Fintype.card (City I n))
    {f : City I n → City I n → ℕ}
    (hl : ∀ i, LocalRailBound R f i) :
    (activePorts R f).Nonempty := by
  have hcity : Nonempty (City I n) := Fintype.card_pos_iff.mp (by omega)
  let i : I := hcity.some.1
  rcases activePorts_rail hl i with h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

/-- The two ends of an odd rail are active. -/
theorem activePorts_odd {f : City I n → City I n → ℕ}
    (hl : ∀ i, LocalRailBound R f i) (i : I)
    (ho : Odd (railCapCount R f (i, false))) :
    (i, false) ∈ activePorts R f ∧ (i, true) ∈ activePorts R f := by
  have ha : 0 < railCapCount R f (i, false) := ho.pos
  have hbodd : Odd (railCapCount R f (i, true)) := by
    apply Nat.not_even_iff_odd.mp
    intro hb
    exact (Nat.not_even_iff_odd.mpr ho) ((hl i).2.1.mp hb)
  exact ⟨(activePorts_mem _).2 (Or.inl ha),
    (activePorts_mem _).2 (Or.inl hbodd.pos)⟩

private theorem exists_path_coloring (A : Fin n → ℕ)
    (a b : ℕ) (u v : Bool)
    (h : u = v ∨ a = 0 ∨ b = 0 ∨ ∃ s, A s = 0) :
    ∃ c : Fin (n + 1) → Bool,
      (0 < a → c 0 = u) ∧
      (0 < b → c (Fin.last n) = v) ∧
      ∀ s, 0 < A s → c s.castSucc = c s.succ := by
  rcases h with h | h | h | ⟨s, hs⟩
  · subst v
    exact ⟨fun _ => u, by simp⟩
  · exact ⟨fun _ => v, by simp [h]⟩
  · exact ⟨fun _ => u, by simp [h]⟩
  · let c : Fin (n + 1) → Bool := fun t => if t.val ≤ s.val then u else v
    refine ⟨c, ?_, ?_, ?_⟩
    · intro _
      simp [c]
    · intro _
      simp [c, Fin.last, s.isLt]
    · intro t ht
      have hts : t ≠ s := by
        intro e
        subst t
        omega
      by_cases hle : t.val ≤ s.val
      · have hnext : t.val + 1 ≤ s.val := by omega
        simp [c, hle, hnext]
      · have hnext : ¬t.val + 1 ≤ s.val := by omega
        simp [c, hle, hnext]

omit [Fintype I] in
private theorem cap_edge_le (f : City I n → City I n → ℕ)
    (p e : I × Bool) (he : e ∈ LineCore.side R p) :
    f (tip n e) (tip n (R e)) ≤ railCapCount R f p := by
  unfold railCapCount
  exact Finset.single_le_sum
    (f := fun q => f (tip n q) (tip n (R q)))
    (fun _ _ => Nat.zero_le _) he

/-- Each compatible coloring is constant on the active ports. -/
theorem activePorts_constant
    (hn : 0 < n) (hsize : 3 ≤ Fintype.card (City I n))
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p)
    (hv : Value r R x) (hx : SubtourFeasible x)
    (f : City I n → City I n → ℕ) (hf : ∀ u v, f u v = f v u)
    (hsupp : ∀ u v, 0 < f u v → 0 < x u v)
    (hcut : ∀ z, PathSubtour.Nonconstant z →
      2 ≤ railCut f z ∧ Even (railCut f z))
    (g : I × Bool → Bool) (hcap : ∀ p, g p = g (R p))
    (hodd : ∀ i, Odd (railCapCount R f (i, false)) →
      g (i, false) = g (i, true))
    (heven : ∀ i, Even (railCapCount R f (i, false)) →
      0 < railCapCount R f (i, false) →
      0 < railCapCount R f (i, true) →
      (∀ t, 0 < railStepCount f i t) →
      g (i, false) = g (i, true)) :
    ∀ p ∈ activePorts R f, ∀ q ∈ activePorts R f, g p = g q := by
  intro p hp q hq
  by_contra hpq
  have hchoice (i : I) :
      ∃ c : Fin (n + 1) → Bool,
        (0 < railCapCount R f (i, false) → c 0 = g (i, false)) ∧
        (0 < railCapCount R f (i, true) → c (Fin.last n) = g (i, true)) ∧
        ∀ t, 0 < railStepCount f i t → c t.castSucc = c t.succ := by
    apply exists_path_coloring
    by_cases heq : g (i, false) = g (i, true)
    · exact Or.inl heq
    by_cases ha : railCapCount R f (i, false) = 0
    · exact Or.inr (Or.inl ha)
    by_cases hb : railCapCount R f (i, true) = 0
    · exact Or.inr (Or.inr (Or.inl hb))
    have he : Even (railCapCount R f (i, false)) :=
      Nat.not_odd_iff_even.mp fun ho => heq (hodd i ho)
    by_cases hs : ∀ t, 0 < railStepCount f i t
    · exact (heq (heven i he (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hs)).elim
    · push_neg at hs
      exact Or.inr (Or.inr (Or.inr ⟨hs.choose,
        Nat.eq_zero_of_le_zero hs.choose_spec⟩))
  choose c hc using hchoice
  let z : City I n → Bool := fun u => c u.1 u.2
  have hstep (i : I) (t : Fin n) (ht : 0 < railStepCount f i t) :
      z (i, t.castSucc) = z (i, t.succ) := (hc i).2.2 t ht
  have hport (s : I × Bool) (hs : 0 < railCapCount R f s) :
      z (tip n s) = g s := by
    rcases s with ⟨i, b⟩
    cases b
    · simpa [z, tip] using (hc i).1 hs
    · simpa [z, tip] using (hc i).2.1 hs
  have hcapedge (s : I × Bool)
      (hs : 0 < f (tip n s) (tip n (R s))) :
      z (tip n s) = z (tip n (R s)) := by
    have hs1 : 0 < railCapCount R f s := lt_of_lt_of_le hs
      (cap_edge_le f s s ((LineCore.mem_side s s).2 (Or.inl rfl)))
    have hs2 : 0 < railCapCount R f (R s) := lt_of_lt_of_le hs
      (cap_edge_le f (R s) s ((LineCore.mem_side (R s) s).2 (Or.inr rfl)))
    rw [hport s hs1, hport (R s) hs2]
    exact hcap s
  have hactive (s : I × Bool) (hs : s ∈ activePorts R f) :
      ∃ u : City I n, z u = g s := by
    rcases (activePorts_mem s).1 hs with hs | hs | hs
    · exact ⟨tip n s, hport s hs⟩
    · exact ⟨tip n (R s), (hport (R s) hs).trans (hcap s).symm⟩
    · refine ⟨tip n (R (R s)), (hport (R (R s)) hs).trans ?_⟩
      exact ((hcap s).trans (hcap (R s))).symm
  obtain ⟨u, hu⟩ := hactive p hp
  obtain ⟨v, hvz⟩ := hactive q hq
  have hz : PathSubtour.Nonconstant z := ⟨u, v, by simpa [hu, hvz] using hpq⟩
  have hpositive := (hcut z hz).1
  have hraw := path_cut_weight r (rails n) (fun _ => n)
    (fun i a => (i, a)) (fun _ => rfl) (rails_nodup n)
    (fun _ _ => rails_disjoint n) (by intro i; rw [rails_length]; omega)
    hsize hx hv hR hsep f hf hsupp z
  rw [hraw] at hpositive
  simp only [portCity_rails] at hpositive
  have hstepzero (i : I) (t : Fin n) :
      (if z (i, t.castSucc) ≠ z (i, t.succ) then
        f (i, t.castSucc) (i, t.succ) else 0) = 0 := by
    by_cases ht : 0 < f (i, t.castSucc) (i, t.succ)
    · rw [if_neg]
      exact fun hne => hne (hstep i t ht)
    · have he : f (i, t.castSucc) (i, t.succ) = 0 := Nat.eq_zero_of_not_pos ht
      simp [he]
  have hcapzero (s : I × Bool) :
      (if z (tip n s) ≠ z (tip n (R s)) then
        f (tip n s) (tip n (R s)) else 0) = 0 := by
    by_cases hs : 0 < f (tip n s) (tip n (R s))
    · rw [if_neg]
      exact fun hne => hne (hcapedge s hs)
    · have he : f (tip n s) (tip n (R s)) = 0 := Nat.eq_zero_of_not_pos hs
      simp [he]
  simp_rw [hstepzero, hcapzero] at hpositive
  simp at hpositive

private theorem odd_rail_at_cap {f : City I n → City I n → ℕ}
    (hl : ∀ i, LocalRailBound R f i)
    (hm : Matching R (evenRails R f)) (p : I × Bool) :
    ∃ q, (q = p ∨ q = R p) ∧
      Odd (railCapCount R f (q.1, false)) := by
  by_cases hp : p.1 ∈ evenRails R f
  · have hr : (R p).1 ∉ evenRails R f := by
      intro hmem
      have h := hm p
      unfold Hits at h
      simp [hp, hmem] at h
      omega
    refine ⟨R p, Or.inr rfl, Nat.not_even_iff_odd.mp ?_⟩
    intro he
    exact hr ((evenRails_iff hl ((R p).1, false)).2 he)
  · refine ⟨p, Or.inl rfl, Nat.not_even_iff_odd.mp ?_⟩
    intro he
    exact hp ((evenRails_iff hl (p.1, false)).2 he)

/-- Active-port constancy gives the full-connector conclusion. -/
theorem full_connector
    (hn : 0 < n) (hsize : 3 ≤ Fintype.card (City I n))
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p)
    (htri : ∀ p, R (R (R p)) = p)
    (hv : Value r R x) (hx : SubtourFeasible x)
    (f : City I n → City I n → ℕ) (hf : ∀ u v, f u v = f v u)
    (hsupp : ∀ u v, 0 < f u v → 0 < x u v)
    (hcut : ∀ z, PathSubtour.Nonconstant z →
      2 ≤ railCut f z ∧ Even (railCut f z))
    (hl : ∀ i, LocalRailBound R f i)
    (hm : Matching R (evenRails R f))
    (g : I × Bool → Bool) (hg : PathSubtour.Nonconstant g)
    (hcap : ∀ p, g p = g (R p))
    (hodd : ∀ i, Odd (railCapCount R f (i, false)) →
      g (i, false) = g (i, true)) :
    ∃ i,
      Even (railCapCount R f (i, false)) ∧
      0 < railCapCount R f (i, false) ∧
      0 < railCapCount R f (i, true) ∧
      ∀ t, 0 < railStepCount f i t := by
  by_contra! hfull
  have hconst := activePorts_constant hn hsize hR hsep hv hx f hf hsupp hcut
    g hcap hodd (fun i he ha hb hs => False.elim
      ((hfull i he ha hb).elim fun t ht => (not_lt_of_ge ht) (hs t)))
  have hall (p : I × Bool) : p ∈ activePorts R f := by
    obtain ⟨q, hq, hqodd⟩ := odd_rail_at_cap hl hm p
    have hqa : q ∈ activePorts R f := by
      rcases q with ⟨i,b⟩
      cases b
      · exact (activePorts_odd hl i hqodd).1
      · exact (activePorts_odd hl i hqodd).2
    rcases hq with rfl | rfl
    · exact hqa
    · exact (activePorts_rotate htri p).mp hqa
  obtain ⟨p, q, hpq⟩ := hg
  exact hpq (hconst p (hall p) q (hall q))

#print axioms activePorts_constant
#print axioms full_connector

end

end RailBridge.Subdivision
