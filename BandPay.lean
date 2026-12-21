import BandBits

/-!
# Assign each edge to one of twelve repairs

At an interior gap the first copy receives the short edge.
The second copy receives the chord to the right.
-/

namespace RailBridge.Paired.CycleBand
open Finset
variable {m : ℕ}

abbrev Sample := Fin 6 × Bool

def assign (m : ℕ) (k : Fin 4) (l : ℕ → Fin 6) (i : ℕ) (chord : Bool) : Sample :=
  if chord then (l (i-1),true)
  else if i = 1 then (endpoint k,false)
  else if i = m-1 then (endpoint k,true)
  else (l i,false)

def repair (k : Fin 4) (l : ℕ → Fin 6) (s : Sample) : Finset (Edge m) :=
  univ.filter fun e => assign m k l e.1.val e.2 = s

theorem repair_sum (w : Edge m → ℝ) (k : Fin 4) (l : ℕ → Fin 6) :
    ∑ s : Sample, ∑ e ∈ repair k l s, w e = ∑ e, w e := by
  simp only [repair,sum_filter]
  rw [sum_comm]
  simp

def pos (m j : ℕ) : City m := ⟨min j m,by omega⟩

theorem pos_val {i : ℕ} (hi : i ≤ m) : (pos m i).val = i := min_eq_left hi

theorem pos_ne {i : ℕ} (hi : 1 ≤ i) (hj : i ≤ m) : pos m i ≠ 0 :=
  fun h => by have he := congrArg Fin.val h; rw [pos_val hj,Fin.val_zero] at he; omega

private theorem next_pos {i : ℕ} (hi : i < m) : front (pos m i) = pos m (i+1) := by
  apply Fin.ext
  simp [front,pos_val (by omega : i ≤ m),pos_val (by omega : i+1 ≤ m),hi.ne]

private theorem prev_pos {i : ℕ} (hi : 1 ≤ i) (hj : i ≤ m) :
    back (pos m i) = pos m (i-1) := by
  apply Fin.ext
  simp [back,pos_val hj,pos_val (by omega : i-1 ≤ m),show i ≠ 0 by omega]

variable {k : Fin 4} {l : ℕ → Fin 6} {s : Sample} {b : Bool} {f : City m → Bool}

abbrev Test (k : Fin 4) (l : ℕ → Fin 6) (s : Sample) (b : Bool) (f : City m → Bool) :=
  ∀ e ∈ color (paint (bit k l s.1)) b ∪ repair k l s,
    (graph e).1 ≠ 0 → (graph e).2 ≠ 0 → f (graph e).1 = f (graph e).2

theorem short (hf : Test k l s b f) {i : ℕ} (hi : 1 ≤ i) (hj : i < m)
    (he : (bit k l s.1 i ^^ bit k l s.1 (i+1)) = b ∨ assign m k l i false = s) :
    f (pos m i) = f (pos m (i+1)) := by
  have h := hf (pos m i,false)
  simp only [color,repair, mem_union,mem_filter,mem_univ,true_and,paint,graph,
    Bool.false_eq_true, if_false,next_pos hj,pos_val hj.le,pos_val (by omega : i+1 ≤ m)] at h
  exact h he (pos_ne hi hj.le) (pos_ne (by omega) (by omega))

theorem chord (hf : Test k l s b f) {i : ℕ} (hi : 2 ≤ i) (hj : i < m)
    (he : bit k l s.1 i = b ∨ assign m k l i true = s) :
    f (pos m (i-1)) = f (pos m (i+1)) := by
  have h := hf (pos m i,true)
  simp only [color,repair,mem_union,mem_filter,mem_univ,true_and,paint,graph,
    if_true,next_pos hj,prev_pos (by omega : 1 ≤ i) hj.le,pos_val hj.le] at h
  exact h he (pos_ne (by omega) (by omega)) (pos_ne (by omega) (by omega))

theorem closing (hm : 7 ≤ m) (hf : Test k l s b f) (he : bit k l s.1 0 = b) :
    f (pos m 1) = f (pos m m) := by
  have h := hf (0,true)
  have h₀ : back (0 : City m) = pos m m := by ext; simp [back,pos]
  have h₁ : front (0 : City m) = pos m 1 := by
    apply Fin.ext
    simp [front,show 0 ≠ m by omega,pos_val (by omega : 1 ≤ m)]
  simp only [color,repair,mem_union,mem_filter,mem_univ,true_and,paint,graph,
    if_true,h₀,h₁,Fin.val_zero] at h
  exact (h (Or.inl he) (pos_ne (by omega) le_rfl) (pos_ne le_rfl (by omega))).symm

theorem outer_repair (hm : 7 ≤ m) (hf : Test k l s b f) (hs : s.1 = endpoint k) :
    f (pos m 1) = f (pos m 2) ∨ f (pos m (m-1)) = f (pos m m) := by
  rcases s with ⟨h,_|_⟩
  · exact Or.inl (short hf (i := 1) le_rfl (by omega)
      (Or.inr (by simp [assign,show h = endpoint k from hs])))
  · right
    have h' := short hf (i := m-1) (by omega) (by omega)
      (Or.inr (by simp [assign,show m-1 ≠ 1 by omega,show h = endpoint k from hs]))
    rwa [show m-1+1 = m by omega] at h'

theorem inner_repair (hl : Labels m k l) (hf : Test k l s true f)
    (i : ℕ) (hi : 2 ≤ i) (hj : i+1 < m)
    (ha : bit k l s.1 i = false) (hb : bit k l s.1 (i+1) = false) :
    f (pos m i) = f (pos m (i+1)) := by
  obtain ⟨he,hc⟩ := double_zero hl s.1 i hi hj ha hb
  rcases s with ⟨h,_|_⟩
  · exact short hf (by omega) (by omega) (Or.inr (by
      simp [assign,show i ≠ 1 by omega,show i ≠ m-1 by omega,show l i = h from he]))
  · have h₁ := chord hf (i := i+1) (by omega) hj
      (Or.inr (by simp [assign,show l i = h from he]))
    have h₂ := short hf (i := i+1) (by omega) hj
      (Or.inl (by rw [hb, Bool.false_xor]; exact hc))
    rw [Nat.add_sub_cancel] at h₁
    exact h₁.trans h₂.symm

#print axioms repair_sum
#print axioms inner_repair
end RailBridge.Paired.CycleBand
