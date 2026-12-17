import RootedTriples
import AttachExceptions

namespace TourDecomposition.Quartet
open Finset TreeBalance

variable {V : Type*}

/-- The pairs `ab` and `cd` give the unique minimum total cost. -/
def Wins (q : V → V → ℚ) (a b c d : V) : Prop :=
  q a b + q c d < q a c + q b d ∧ q a b + q c d < q a d + q b c

instance (q : V → V → ℚ) (a b c d : V) : Decidable (Wins q a b c d) := by
  unfold Wins
  infer_instance

/-- With anchor `r`, the comparison selects a pair from the triple. -/
abbrev close (q : V → V → ℚ) (r a b c : V) : Prop := Wins q a b c r

theorem wins_gauge (q : V → V → ℚ) (p : V → ℚ) :
    Wins (fun x y => q x y + p x + p y) = Wins q := by
  funext a b c d
  apply propext
  simp only [Wins]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem wins_of_strict {q : V → V → ℚ} (hs : ∀ a b, q a b = q b a)
    {S A : Finset V} (h : StrictOn q S A)
    {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (haA : a ∈ A) (hbA : b ∈ A) (hcA : c ∉ A) (hdA : d ∉ A)
    (hab : a ≠ b) (hcd : c ≠ d) : Wins q a b c d := by
  have h₁ := h c a d b hc ha hd hb hcA hdA haA hbA hcd hab
  have h₂ := h d a c b hd ha hc hb hdA hcA haA hbA hcd.symm hab
  rw [hs c a,hs d b,add_comm (q c d)] at h₁
  rw [hs d a,hs c b,hs d c,add_comm (q c d)] at h₂
  exact ⟨h₁,h₂⟩

variable [DecidableEq V]

/-- The first three tests specify the selected pair.
The other tests relate two triples and remove the anchor. -/
def Good (q : V → V → ℚ) (S : Finset V) : Prop :=
  ∀ r ∈ S, ∀ a ∈ S.erase r, ∀ b ∈ S.erase r, ∀ c ∈ S.erase r,
    a ≠ b → a ≠ c → b ≠ c →
      ((close q r a b c → close q r b a c) ∧
       (close q r a b c ∨ close q r a c b ∨ close q r b c a) ∧
       (close q r a b c → ¬ close q r a c b)) ∧
      ∀ d ∈ S.erase r, a ≠ d → b ≠ d → c ≠ d →
        (close q r a b c → close q r a c d → close q r a b d ∧ close q r b c d) ∧
        (close q r a b c → close q r a d c → close q r b d c) ∧
        (close q r a b c → close q r a b d → Wins q a b c d)

instance (q : V → V → ℚ) (S : Finset V) : Decidable (Good q S) := by
  unfold Good
  infer_instance

theorem good_gauge (q : V → V → ℚ) (p : V → ℚ) :
    Good (fun x y => q x y + p x + p y) = Good q := by
  funext S
  unfold Good close
  rw [wins_gauge]

theorem good_empty (q : V → V → ℚ) : Good q ∅ := by simp [Good]

variable {q : V → V → ℚ} {S T : Finset V}

theorem Good.laws (h : Good q S) {r : V} (hr : r ∈ S) :
    RootedTriples.Laws (close q r) (S.erase r) where
  symm ha hb hc hab hac hbc := (h r hr _ ha _ hb _ hc hab hac hbc).1.1
  total ha hb hc hab hac hbc := (h r hr _ ha _ hb _ hc hab hac hbc).1.2.1
  excl ha hb hc hab hac hbc := (h r hr _ ha _ hb _ hc hab hac hbc).1.2.2
  law1 ha hb hc hd hab hac had hbc hbd hcd :=
    ((h r hr _ ha _ hb _ hc hab hac hbc).2 _ hd had hbd hcd).1
  law2 ha hb hc hd hab hac had hbc hbd hcd :=
    ((h r hr _ ha _ hb _ hc hab hac hbc).2 _ hd had hbd hcd).2.1

theorem Good.subset (h : Good q S) (hT : T ⊆ S) : Good q T := by
  intro r hr a ha b hb c hc hab hac hbc
  have hsub : T.erase r ⊆ S.erase r := erase_subset_erase r hT
  have h' := h r (hT hr) a (hsub ha) b (hsub hb) c (hsub hc) hab hac hbc
  exact ⟨h'.1,fun d hd => h'.2 d (hsub hd)⟩

/-- A failure of the tests has a witness on at most five cities. -/
theorem good_local (q : V → V → ℚ) (S : Finset V) :
    Good q S ↔ ∀ A ⊆ S, A.card ≤ 5 → Good q A := by
  refine ⟨fun h _ hA _ => h.subset hA,?_⟩
  intro h r hr a ha b hb c hc hab hac hbc
  obtain ⟨har,ha⟩ := mem_erase.mp ha
  obtain ⟨hbr,hb⟩ := mem_erase.mp hb
  obtain ⟨hcr,hc⟩ := mem_erase.mp hc
  let A : Finset V := {r,a,b,c}
  have hA : A ⊆ S :=
    insert_subset hr (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
  have hcard : A.card ≤ 4 := by
    unfold A
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (by simp)))))
  have hrA : r ∈ A := by simp [A]
  have haA : a ∈ A.erase r := by simp [A,har]
  have hbA : b ∈ A.erase r := by simp [A,hbr]
  have hcA : c ∈ A.erase r := by simp [A,hcr]
  refine ⟨(h A hA (by omega) r hrA a haA b hbA c hcA hab hac hbc).1,?_⟩
  intro d hd had hbd hcd
  obtain ⟨hdr,hd⟩ := mem_erase.mp hd
  have hB := h (insert d A) (insert_subset hd hA)
    ((card_insert_le _ _).trans (Nat.succ_le_succ hcard))
  have hsub : A.erase r ⊆ (insert d A).erase r :=
    erase_subset_erase r (subset_insert _ _)
  exact (hB r (mem_insert_of_mem hrA) a (hsub haA) b (hsub hbA) c (hsub hcA)
    hab hac hbc).2 d (by simp [hdr]) had hbd hcd

#print axioms wins_gauge
#print axioms good_gauge
#print axioms Good.laws
#print axioms good_local
end TourDecomposition.Quartet
