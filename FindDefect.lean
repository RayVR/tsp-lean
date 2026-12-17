import GlobalPorts

namespace TourDecomposition.FindDefect
open Finset

variable {V : Type*} [LinearOrder V] [Fintype V]

theorem findSome_some {f : α → Option β} {xs : List α} {y : β}
    (h : xs.findSome? f = some y) : ∃ x ∈ xs, f x = some y := by
  induction xs with
  | nil => simp [List.findSome?] at h
  | cons x xs ih =>
      simp only [List.findSome?] at h
      split at h
      · rename_i y' heq
        exact ⟨x,List.mem_cons_self,heq.trans h⟩
      · obtain ⟨z,hz,heq⟩ := ih h
        exact ⟨z,List.mem_cons_of_mem _ hz,heq⟩

theorem findSome_isSome {f : α → Option β} {xs : List α}
    (h : ∃ x ∈ xs, (f x).isSome = true) : (xs.findSome? f).isSome = true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
      obtain ⟨z,hz,hzsome⟩ := h
      simp only [List.mem_cons] at hz
      rcases hz with rfl|hz
      · obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hzsome
        simp [List.findSome?,hy]
      · simp only [List.findSome?]
        split
        · simp
        · exact ih ⟨z,hz,hzsome⟩

/-- A hitting set contains one vertex from each constraint. -/
def Hits (D : Finset V) (F : Finset (Finset V)) : Prop :=
  ∀ Q ∈ F, ∃ v ∈ Q, v ∈ D

/-- Remove the constraints that contain `v`. -/
def residual (F : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  F.filter fun Q => v ∉ Q

def setKey (Q : Finset V) : Finset.Colex V := Finset.Colex.toColex Q

def setLE (Q R : Finset V) : Prop := setKey Q ≤ setKey R

instance setLEDecidable : DecidableRel (setLE (V := V)) := fun _ _ => by
  unfold setLE
  infer_instance

instance setLETrans : IsTrans (Finset V) (setLE (V := V)) :=
  ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩

instance setLEAntisymm : IsAntisymm (Finset V) (setLE (V := V)) := by
  constructor
  intro Q R h₁ h₂
  have h := le_antisymm h₁ h₂
  exact congrArg Finset.Colex.ofColex h

instance setLETotal : IsTotal (Finset V) (setLE (V := V)) :=
  ⟨fun _ _ => le_total _ _⟩

/-- The search branches on the vertices of one constraint. -/
def search : ℕ → Finset (Finset V) → Option (Finset V)
  | 0, F => if F = ∅ then some ∅ else none
  | k + 1, F =>
      match F.sort setLE with
      | [] => some ∅
      | Q :: _ => (Q.sort (· ≤ ·)).findSome?
          (fun v => (search k (residual F v)).map (insert v))

omit [Fintype V] in
private theorem head_mem_of_sort_eq {F : Finset (Finset V)} {Q : Finset V} {qs}
    (h : F.sort setLE = Q :: qs) : Q ∈ F := by
  apply (Finset.mem_sort setLE).mp
  rw [h]
  exact List.mem_cons_self

omit [Fintype V] in
theorem search_sound {k : ℕ} {F : Finset (Finset V)} {D : Finset V}
    (h : search k F = some D) : D.card ≤ k ∧ Hits D F := by
  induction k generalizing F D with
  | zero =>
      unfold search at h
      split at h
      · rename_i he
        obtain rfl := Option.some.inj h
        exact ⟨by simp,by simp [Hits,he]⟩
      · contradiction
  | succ k ih =>
      unfold search at h
      split at h
      · rename_i he
        obtain rfl := Option.some.inj h
        have hF : F = ∅ := by
          apply eq_empty_iff_forall_not_mem.mpr
          intro Q hQ
          have hmem : Q ∈ F.sort setLE := (Finset.mem_sort setLE).mpr hQ
          rw [he] at hmem
          contradiction
        exact ⟨by simp,by simp [Hits,hF]⟩
      · rename_i Q qs he
        obtain ⟨v,hv,hvsearch⟩ := findSome_some h
        obtain ⟨E,hE,hins⟩ := Option.map_eq_some_iff.mp hvsearch
        obtain rfl := hins
        have hspec := ih hE
        constructor
        · exact (card_insert_le _ _).trans (Nat.add_le_add_right hspec.1 1)
        · intro R hRF
          by_cases hvR : v ∈ R
          · exact ⟨v,hvR,mem_insert_self _ _⟩
          · obtain ⟨w,hwR,hwE⟩ := hspec.2 R (mem_filter.mpr ⟨hRF,hvR⟩)
            exact ⟨w,hwR,mem_insert_of_mem hwE⟩

omit [Fintype V] in
theorem search_complete {k : ℕ} {F : Finset (Finset V)}
    (hne : ∀ Q ∈ F, Q.Nonempty) {D : Finset V} (hcard : D.card ≤ k)
    (hhit : Hits D F) : (search k F).isSome = true := by
  induction k generalizing F D with
  | zero =>
      have hDe : D = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hFe : F = ∅ := by
        by_contra h
        obtain ⟨Q,hQ⟩ := nonempty_iff_ne_empty.mpr h
        obtain ⟨v,_,hv⟩ := hhit Q hQ
        simp [hDe] at hv
      simp [search,hFe]
  | succ k ih =>
      unfold search
      split
      · simp
      · rename_i Q qs he
        have hQF := head_mem_of_sort_eq he
        obtain ⟨v,hvQ,hvD⟩ := hhit Q hQF
        have hDcard : (D.erase v).card ≤ k := by
          rw [card_erase_of_mem hvD]
          omega
        have hres : Hits (D.erase v) (residual F v) := by
          intro R hR
          obtain ⟨hRF,hvR⟩ := mem_filter.mp hR
          obtain ⟨w,hwR,hwD⟩ := hhit R hRF
          exact ⟨w,hwR,mem_erase.mpr ⟨fun h => hvR (h ▸ hwR),hwD⟩⟩
        have hne' : ∀ R ∈ residual F v, R.Nonempty := fun R hR => hne R (mem_filter.mp hR).1
        have hrec := ih hne' hDcard hres
        apply findSome_isSome
        refine ⟨v,?_,?_⟩
        · exact (Finset.mem_sort (· ≤ ·)).mpr hvQ
        · simpa using hrec

omit [Fintype V] in
theorem search_success_iff {k : ℕ} {F : Finset (Finset V)}
    (hne : ∀ Q ∈ F, Q.Nonempty) :
    (search k F).isSome = true ↔ ∃ D : Finset V, D.card ≤ k ∧ Hits D F := by
  constructor
  · intro h
    obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp h
    exact ⟨D,search_sound hD⟩
  · rintro ⟨D,hcard,hhit⟩
    exact search_complete hne hcard hhit

/-- Count all nodes in the full search tree. -/
def searchNodes : ℕ → Finset (Finset V) → ℕ
  | 0, _ => 1
  | k + 1, F =>
      match F.sort setLE with
      | [] => 1
      | Q :: _ => 1 + ∑ v ∈ Q, searchNodes k (residual F v)

/-- The geometric search-tree bound for constraints of width `w`. -/
def nodeBound (w : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + w * nodeBound w k

omit [Fintype V] in
theorem searchNodes_le {k : ℕ} {F : Finset (Finset V)}
    {w : ℕ} (hwidth : ∀ Q ∈ F, Q.card ≤ w) : searchNodes k F ≤ nodeBound w k := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
      unfold searchNodes nodeBound
      split
      · omega
      · rename_i Q qs he
        have hQ := head_mem_of_sort_eq he
        have hsum : (∑ v ∈ Q, searchNodes k (residual F v)) ≤ Q.card * nodeBound w k := by
          apply sum_le_card_nsmul
          intro v _
          apply ih
          intro R hR
          exact hwidth R (mem_filter.mp hR).1
        calc
          1 + ∑ v ∈ Q, searchNodes k (residual F v) ≤ 1 + Q.card * nodeBound w k :=
            Nat.add_le_add_left hsum 1
          _ ≤ 1 + w * nodeBound w k := by
            exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hwidth Q hQ)) 1

section Violations

/-- The four vertices of an exchange. -/
def quadVertices (z : V × V × V × V) : Finset V :=
  {z.1,z.2.1,z.2.2.1,z.2.2.2}

/-- All four-vertex constraints from unfavorable clean exchanges. -/
def violations (cuts : Finset (Finset V)) (q : V → V → ℚ) : Finset (Finset V) :=
  ((univ : Finset (V × V × V × V)).filter fun z =>
    ∃ C ∈ cuts,
      z.1 ∉ C ∧ z.2.2.1 ∉ C ∧ z.2.1 ∈ C ∧ z.2.2.2 ∈ C ∧
      z.1 ≠ z.2.2.1 ∧ z.2.1 ≠ z.2.2.2 ∧
      q z.1 z.2.1 + q z.2.2.1 z.2.2.2 < q z.1 z.2.2.1 + q z.2.1 z.2.2.2).image
    quadVertices

/-- A defect set meets each unfavorable exchange. -/
def IsDefect (cuts : Finset (Finset V)) (q : V → V → ℚ) (D : Finset V) : Prop :=
  ∀ C ∈ cuts, ∀ u v x y,
    u ∉ C → x ∉ C → v ∈ C → y ∈ C →
    u ∉ D → v ∉ D → x ∉ D → y ∉ D →
    u ≠ x → v ≠ y → q u x + q v y ≤ q u v + q x y

theorem violations_nonempty {cuts : Finset (Finset V)} {q : V → V → ℚ}
    {Q : Finset V} (hQ : Q ∈ violations cuts q) : Q.Nonempty := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hQ
  exact ⟨z.1,by simp [quadVertices]⟩

theorem violations_card_le_four {cuts : Finset (Finset V)} {q : V → V → ℚ}
    {Q : Finset V} (hQ : Q ∈ violations cuts q) : Q.card ≤ 4 := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hQ
  have h₁ := card_insert_le z.1 {z.2.1,z.2.2.1,z.2.2.2}
  have h₂ := card_insert_le z.2.1 {z.2.2.1,z.2.2.2}
  have h₃ := card_insert_le z.2.2.1 {z.2.2.2}
  simp only [quadVertices]
  simp at h₃
  omega

theorem defect_iff_hits (cuts : Finset (Finset V)) (q : V → V → ℚ) (D : Finset V) :
    IsDefect cuts q D ↔ Hits D (violations cuts q) := by
  constructor
  · intro hd Q hQ
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hQ
    obtain ⟨_,⟨C,hC,hout₁,hout₂,hin₁,hin₂,hne₁,hne₂,hbad⟩⟩ := mem_filter.mp hz
    by_contra hhit
    push_neg at hhit
    have hgood := hd C hC z.1 z.2.1 z.2.2.1 z.2.2.2 hout₁ hout₂ hin₁ hin₂
      (hhit z.1 (by simp [quadVertices])) (hhit z.2.1 (by simp [quadVertices]))
      (hhit z.2.2.1 (by simp [quadVertices])) (hhit z.2.2.2 (by simp [quadVertices])) hne₁ hne₂
    exact (not_lt_of_ge hgood) hbad
  · intro hhit C hC u v x y hout₁ hout₂ hin₁ hin₂ hu hv hx hy hne₁ hne₂
    apply le_of_not_gt
    intro hbad
    let z : V × V × V × V := (u,v,x,y)
    have hz : quadVertices z ∈ violations cuts q := by
      apply mem_image.mpr
      refine ⟨z,mem_filter.mpr ⟨mem_univ _,⟨C,hC,hout₁,hout₂,hin₁,hin₂,hne₁,hne₂,hbad⟩⟩,rfl⟩
    obtain ⟨w,hwQ,hwD⟩ := hhit _ hz
    simp only [z,quadVertices,mem_insert,mem_singleton] at hwQ
    rcases hwQ with rfl|rfl|rfl|rfl
    · exact hu hwD
    · exact hv hwD
    · exact hx hwD
    · exact hy hwD

/-- One set of size at most `k` must cover all violations. -/
def findDefect (cuts : Finset (Finset V)) (q : V → V → ℚ) (k : ℕ) : Option (Finset V) :=
  search k (violations cuts q)

theorem findDefect_sound {cuts : Finset (Finset V)} {q : V → V → ℚ} {k : ℕ}
    {D : Finset V} (h : findDefect cuts q k = some D) : D.card ≤ k ∧ IsDefect cuts q D := by
  have hs := search_sound h
  exact ⟨hs.1,(defect_iff_hits cuts q D).mpr hs.2⟩

theorem findDefect_success_iff (cuts : Finset (Finset V)) (q : V → V → ℚ) (k : ℕ) :
    (findDefect cuts q k).isSome = true ↔
      ∃ D : Finset V, D.card ≤ k ∧ IsDefect cuts q D := by
  rw [findDefect,search_success_iff (fun Q hQ => violations_nonempty hQ)]
  exact exists_congr fun D => and_congr_right fun _ => defect_iff_hits cuts q D |>.symm

theorem findDefect_failure_iff (cuts : Finset (Finset V)) (q : V → V → ℚ) (k : ℕ) :
    findDefect cuts q k = none ↔
      ¬ ∃ D : Finset V, D.card ≤ k ∧ IsDefect cuts q D := by
  constructor
  · intro hnone hex
    have hs := (findDefect_success_iff cuts q k).mpr hex
    rw [hnone] at hs
    contradiction
  · intro hno
    cases h : findDefect cuts q k with
    | none => rfl
    | some D =>
        exact False.elim (hno ⟨D,(findDefect_sound h).1,(findDefect_sound h).2⟩)

theorem findDefect_searchNodes_le (cuts : Finset (Finset V)) (q : V → V → ℚ) (k : ℕ) :
    searchNodes k (violations cuts q) ≤ nodeBound 4 k :=
  searchNodes_le fun _ hQ => violations_card_le_four hQ

#print axioms search_success_iff
#print axioms searchNodes_le
#print axioms findDefect_sound
#print axioms findDefect_success_iff
#print axioms findDefect_failure_iff
#print axioms findDefect_searchNodes_le

end Violations
end TourDecomposition.FindDefect
