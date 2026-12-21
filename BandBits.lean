import BandGraph
import BandWords

/-!
# The chord bits and their two ends

Each sample has a label. The labels at the two positions beside a short edge specify the chord color.
The chord across the root has a separate rule.
-/

namespace RailBridge.Paired.CycleBand

def atRoot (k : Fin 4) (h : Fin 6) : Bool :=
  decide ((if k < 2 then 2 else 4 : Fin 6) ≤ h)

def atPair (a b h : Fin 6) : Bool := decide (h ≠ a ∧ h ≠ b)

def bit (k : Fin 4) (l : ℕ → Fin 6) (h : Fin 6) (i : ℕ) : Bool :=
  if i = 0 then atRoot k h else atPair (l (i-1)) (l i) h

def endpoint (k : Fin 4) : Fin 6 := if k = 3 then 4 else 0

variable {m : ℕ} {k : Fin 4} {l : ℕ → Fin 6}

theorem window (hl : Labels m k l) (i : ℕ) (hi : i+3 ≤ m) :
    Distinct (l i) (l (i+1)) (l (i+2)) (l (i+3)) := hl.1 ⟨i,by omega⟩

theorem some_zero (hm : 7 ≤ m) (hl : Labels m k l) (h : Fin 6) :
    ∃ i, 1 ≤ i ∧ i ≤ m ∧ bit k l h i = false := by
  obtain ⟨⟨j,hj⟩,he⟩ := hl.2.1 h
  change l j = h at he
  by_cases hz : j = 0
  · subst j
    exact ⟨1,by omega,by omega,by simp [bit,atPair,he]⟩
  exact ⟨j,by omega,by omega,by simp [bit,hz,atPair,he]⟩

theorem no_middle_zero (hl : Labels m k l) (h : Fin 6)
    (i : ℕ) (hi : 2 ≤ i) (hj : i < m)
    (hz : bit k l h i = false) : bit k l h (i-1) ≠ bit k l h (i+1) := by
  have hd := window hl (i-2) (by omega)
  rw [show i-2+1 = i-1 by omega,show i-2+2 = i by omega,
    show i-2+3 = i+1 by omega] at hd
  obtain ⟨ha,hb,_,hc,he,hf⟩ := hd
  have hor : h = l (i-1) ∨ h = l i := by
    by_contra! hn
    simp [bit,atPair,show i ≠ 0 by omega,hn.1,hn.2] at hz
  rcases hor with rfl | rfl <;>
    simp [bit,atPair,show i-1 ≠ 0 by omega,show i-1-1 = i-2 by omega,ha.symm,hb.symm,hc,hc.symm,he,hf]

theorem double_zero (hl : Labels m k l) (h : Fin 6)
    (i : ℕ) (hi : 2 ≤ i) (hj : i+1 < m)
    (hz : bit k l h i = false) (hw : bit k l h (i+1) = false) :
    l i = h ∧ bit k l h (i+2) = true := by
  have hd := window hl (i-1) (by omega)
  rw [show i-1+1 = i by omega,show i-1+2 = i+1 by omega,
    show i-1+3 = i+2 by omega] at hd
  obtain ⟨hd',ha,_,hb,hc,_⟩ := hd
  have he : l i = h := by
    by_contra hn
    by_cases hl' : h = l (i-1)
    · simp [bit,atPair,hl',ha,hd'] at hw
    simp [bit,atPair,show i ≠ 0 by omega,hl',Ne.symm hn] at hz
  exact ⟨he,by simp [bit,atPair,← he,hb,hc]⟩

theorem bits_left (hl : Labels m k l) (h : Fin 6) :
    bit k l h 1 = atPair (first k 0) (first k 1) h ∧
    bit k l h 2 = atPair (first k 1) (first k 2) h := by
  obtain ⟨_,_,a,b,c,_⟩ := hl
  simp [bit,a,b,c]

theorem bits_right (hm : 7 ≤ m) (hl : Labels m k l) (h : Fin 6) :
    bit k l h (m-1) = atPair (last k 0) (last k 1) h ∧
    bit k l h m = atPair (last k 1) (last k 2) h := by
  obtain ⟨_,_,_,_,_,a,b,c⟩ := hl
  simp [bit,show m-1 ≠ 0 by omega,show m ≠ 0 by omega,show m-1-1 = m-2 by omega,a,b,c]

theorem end_bits (hm : 7 ≤ m) (hl : Labels m k l) (h : Fin 6) :
    (bit k l h 1 = false → bit k l h 2 ≠ bit k l h 0) ∧
    (bit k l h m = false → bit k l h (m-1) ≠ bit k l h 0) ∧
    (bit k l h 1 = false → bit k l h m = false → h = endpoint k) := by
  rw [(bits_left hl h).1,(bits_left hl h).2,(bits_right hm hl h).1,(bits_right hm hl h).2]
  change (_ → _ ≠ atRoot k h) ∧ (_ → _ ≠ atRoot k h) ∧ _
  exact (show ∀ k h,
    (atPair (first k 0) (first k 1) h = false → atPair (first k 1) (first k 2) h ≠ atRoot k h) ∧
    (atPair (last k 1) (last k 2) h = false → atPair (last k 0) (last k 1) h ≠ atRoot k h) ∧
    (atPair (first k 0) (first k 1) h = false →
      atPair (last k 1) (last k 2) h = false → h = endpoint k) by decide) k h

#print axioms double_zero
#print axioms end_bits
end RailBridge.Paired.CycleBand
