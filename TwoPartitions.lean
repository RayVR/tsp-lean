import SingleDomino

/-!
# A two-partition lower bound

The fibers of two partitions give proper cuts.
A center cut or a side cut gives the parity unit.
-/

namespace Domino

open Finset FractionalCuts CutObjectives

noncomputable section

private def colors {V J : Type} [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] (f : V → J) (H : V → ℕ) (a : J) (t : ℕ) : Finset J :=
  (univ.erase a).filter fun j => (parityFiber f H j t).Nonempty

private def twoPrice {V J K : Type} [DecidableEq J] [DecidableEq K]
    (f : V → J) (g : V → K) (H : V → ℕ) (u v : V) : ℝ :=
  ((step f u v + step g u v + (step f u v + step g u v + H u + H v) % 2 : ℕ) : ℝ)

private theorem four_mod_two (a b c d : ℕ) :
    (a + b + c + d) % 2 = (a % 2 + b % 2 + c % 2 + d % 2) % 2 := by
  omega

private def bitCut (fu fv fe : Bool) (hu hv s : Fin 2) : ℕ :=
  if fu = false ∧ hu = s then
    if fv = false ∧ hv = s then if fe = true then 0 else 2 else 1
  else if fv = false ∧ hv = s then 1 else 0

private def bitPrice (fe ge : Bool) (hu hv : Fin 2) : ℕ :=
  (if fe = true then 0 else 1) + (if ge = true then 0 else 1) +
    ((if fe = true then 0 else 1) + (if ge = true then 0 else 1) + hu.val + hv.val) % 2

set_option synthInstance.maxSize 2048 in
private theorem bit_base :
    ∀ fu fv gu gv fe ge : Bool, ∀ hu hv s t : Fin 2,
      (fu = true ∨ gu = true) → (fv = true ∨ gv = true) →
      (fe = true → fu = fv) → (fu = true → fv = true → fe = true) →
      (ge = true → gu = gv) → (gu = true → gv = true → ge = true) →
      let p := bitCut fu fv fe hu hv s + bitCut gu gv ge hu hv t
      let cu := fu = true ∧ gu = true ∧ hu.val = t.val
      let cv := fv = true ∧ gv = true ∧ hv.val = t.val
      p ≤ bitPrice fe ge hu hv ∧
      (s.val = t.val → p + (if decide cu ≠ decide cv then 1 else 0) ≤ bitPrice fe ge hu hv) ∧
      (s.val = 1 - t.val → ¬cu → ¬cv →
        p + (if fu ≠ fv then 1 else 0) ≤ bitPrice fe ge hu hv) := by
  dsimp only
  decide +kernel

private theorem color_sum {V J : Type} [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] (f : V → J) (H : V → ℕ) (a : J)
    (t : ℕ) (u v : V) :
    (∑ j ∈ colors f H a t, delta (parityFiber f H j t) u v) =
      if f u ≠ a ∧ H u % 2 = t then
        if f v ≠ a ∧ H v % 2 = t then (if f u = f v then 0 else 2) else 1
      else if f v ≠ a ∧ H v % 2 = t then 1 else 0 := by
  have hempty (j : J) (hj : ¬ (parityFiber f H j t).Nonempty) :
      delta (parityFiber f H j t) u v = 0 := by
    rw [not_nonempty_iff_eq_empty.mp hj]
    simp [delta]
  rw [show (∑ j ∈ colors f H a t, delta (parityFiber f H j t) u v) =
      ∑ j ∈ univ.erase a, delta (parityFiber f H j t) u v by
    unfold colors
    rw [sum_filter]
    exact sum_congr rfl fun j hj => by
      by_cases hn : (parityFiber f H j t).Nonempty
      · simp [hn]
      · simp [hn, hempty j hn]]
  have hall : (∑ j, delta (parityFiber f H j t) u v) =
      if H u % 2 = t then
        if H v % 2 = t then (if f u = f v then 0 else 2) else 1
      else if H v % 2 = t then 1 else 0 := by
    by_cases hut : H u % 2 = t <;> by_cases hvt : H v % 2 = t
    · simp only [hut, hvt, if_true]
      rw [← fiber_delta_sum f u v]
      exact sum_congr rfl fun j _ => by simp [parityFiber, delta, hut, hvt]
    · simp [parityFiber, delta, hut, hvt]
    · simp [parityFiber, delta, hut, hvt]
    · simp [parityFiber, delta, hut, hvt]
  rw [← sum_erase_add univ (fun j => delta (parityFiber f H j t) u v) (mem_univ a)] at hall
  by_cases hua : f u = a <;> by_cases hva : f v = a <;>
    by_cases hut : H u % 2 = t <;> by_cases hvt : H v % 2 = t <;>
    by_cases huv : f u = f v <;> simp_all [parityFiber, delta]
  all_goals norm_num

private theorem colors_cover {V J : Type} [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] (f : V → J) (H : V → ℕ)
    (a : J) (hf : Function.Surjective f) :
    Fintype.card J - 1 ≤ (colors f H a 0).card + (colors f H a 1).card := by
  have hu : colors f H a 0 ∪ colors f H a 1 = univ.erase a := by
    apply Subset.antisymm
    · intro j hj
      simp only [mem_union, colors, mem_filter] at hj
      exact hj.elim And.left And.left
    · intro j hj
      obtain ⟨v, hv⟩ := hf j
      have hn : (parityFiber f H j (H v % 2)).Nonempty := by
        exact ⟨v, by simp [parityFiber, hv]⟩
      rcases Nat.mod_two_eq_zero_or_one (H v) with hp | hp
      · apply mem_union_left
        simpa [colors, hj] using show (parityFiber f H j 0).Nonempty from hp ▸ hn
      · apply mem_union_right
        simpa [colors, hj] using show (parityFiber f H j 1).Nonempty from hp ▸ hn
  have hc := card_union_le (colors f H a 0) (colors f H a 1)
  rw [hu] at hc
  simpa using hc

private theorem color_fiber_proper {V J K : Type} [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (f : V → J) (g : V → K) (H : V → ℕ) (a : J) (b : K)
    (hg : Function.Surjective g) (hk : 3 ≤ Fintype.card K)
    (h : ∀ v, f v = a ∨ g v = b) (j : J) (hj : j ≠ a) (t : ℕ) :
    parityFiber f H j t ≠ univ := by
  obtain ⟨k, hkb⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card K) b
  obtain ⟨v, hv⟩ := hg k
  have hfa : f v = a := (h v).resolve_right (by simpa [hv] using hkb)
  intro heq
  have hmem : v ∈ parityFiber f H j t := by rw [heq]; exact mem_univ v
  have := mem_filter.mp hmem
  exact hj (this.2.1.symm.trans hfa)

private theorem pointwise_base {V J K : Type} [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (f : V → J) (g : V → K) (H : V → ℕ)
    (a : J) (b : K) (h : ∀ v, f v = a ∨ g v = b) (s t : ℕ)
    (hs : s < 2) (ht : t < 2) (u v : V) :
    let p := (∑ j ∈ colors f H a s, delta (parityFiber f H j s) u v) +
        (∑ k ∈ colors g H b t, delta (parityFiber g H k t) u v)
    let C := univ.filter fun z => f z = a ∧ g z = b ∧ H z % 2 = t
    p ≤ twoPrice f g H u v ∧
    (s = t → p + delta C u v ≤ twoPrice f g H u v) ∧
    (s = 1-t → u ∉ C → v ∉ C →
      p + delta (univ.filter fun z => f z ≠ a) u v ≤ twoPrice f g H u v) := by
  let fu : Bool := decide (f u = a)
  let fv : Bool := decide (f v = a)
  let gu : Bool := decide (g u = b)
  let gv : Bool := decide (g v = b)
  let fe : Bool := decide (f u = f v)
  let ge : Bool := decide (g u = g v)
  let hu : Fin 2 := ⟨H u % 2, Nat.mod_lt _ (by decide)⟩
  let hv : Fin 2 := ⟨H v % 2, Nat.mod_lt _ (by decide)⟩
  let sc : Fin 2 := ⟨s, hs⟩
  let tc : Fin 2 := ⟨t, ht⟩
  have hfu : fu = true ∨ gu = true := by simpa [fu, gu] using h u
  have hfv : fv = true ∨ gv = true := by simpa [fv, gv] using h v
  have hfe : fe = true → fu = fv := by
    intro he
    have huv : f u = f v := by simpa [fe] using he
    simp [fu, fv, huv]
  have hfea : fu = true → fv = true → fe = true := by
    intro hua hva
    have hua' : f u = a := by simpa [fu] using hua
    have hva' : f v = a := by simpa [fv] using hva
    simp [fe, hua'.trans hva'.symm]
  have hge : ge = true → gu = gv := by
    intro he
    have huv : g u = g v := by simpa [ge] using he
    simp [gu, gv, huv]
  have hgea : gu = true → gv = true → ge = true := by
    intro hua hva
    have hua' : g u = b := by simpa [gu] using hua
    have hva' : g v = b := by simpa [gv] using hva
    simp [ge, hua'.trans hva'.symm]
  have hb := bit_base fu fv gu gv fe ge hu hv sc tc hfu hfv hfe hfea hge hgea
  have hcuts :
      (∑ j ∈ colors f H a s, delta (parityFiber f H j s) u v) +
          (∑ k ∈ colors g H b t, delta (parityFiber g H k t) u v) =
        ((bitCut fu fv fe hu hv sc + bitCut gu gv ge hu hv tc : ℕ) : ℝ) := by
    rw [color_sum, color_sum]
    simp [bitCut, fu, fv, gu, gv, fe, ge, hu, hv, sc, tc]
  have hprice : twoPrice f g H u v = (bitPrice fe ge hu hv : ℕ) := by
    unfold twoPrice bitPrice step
    by_cases hfuv : f u = f v <;> by_cases hguv : g u = g v
    all_goals
      simp only [hfuv, hguv, if_pos, if_neg]
      rw [four_mod_two]
      simp [fe, ge, hu, hv, hfuv, hguv]
  dsimp only
  rw [hcuts,hprice]
  refine ⟨by exact_mod_cast hb.1,?_,?_⟩
  · intro hst
    have hle := Nat.cast_le (α := ℝ) |>.mpr (hb.2.1 hst)
    simpa [fu,fv,gu,gv,hu,hv,tc,delta] using hle
  · intro hst hnu hnv
    have hle := Nat.cast_le (α := ℝ) |>.mpr (hb.2.2 hst
      (by simpa [fu,gu,hu,tc] using hnu) (by simpa [fv,gv,hv,tc] using hnv))
    simpa [fu,fv,delta] using hle

private theorem selected_cut_lower {V J : Type} [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] {x : V → V → ℝ} (hx : SubtourFeasible x)
    (f : V → J) (H : V → ℕ) (a : J) (t : ℕ)
    (hp : ∀ j ∈ colors f H a t, parityFiber f H j t ≠ univ) :
    2 * ((colors f H a t).card : ℝ) ≤
      ∑ j ∈ colors f H a t, cutWeight x (parityFiber f H j t) := by
  rw [mul_comm]
  simp only [Nat.cast_ofNat, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun j hj => hx.subtour _ (mem_filter.mp hj).2 (hp j hj)

private theorem augmented_lower {V J K : Type} [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (f : V → J) (g : V → K) (H : V → ℕ) (a : J) (b : K)
    (s t : ℕ) (A : Finset V)
    (hLf : ∀ j ∈ colors f H a s, parityFiber f H j s ≠ univ)
    (hRg : ∀ k ∈ colors g H b t, parityFiber g H k t ≠ univ)
    (hA : A.Nonempty) (hpA : A ≠ univ)
    (hdom : ∀ u v,
      (∑ j ∈ colors f H a s, delta (parityFiber f H j s) u v) +
        (∑ k ∈ colors g H b t, delta (parityFiber g H k t) u v) + delta A u v ≤
          twoPrice f g H u v) :
    2 * (((colors f H a s).card + (colors g H b t).card + 1 : ℕ) : ℝ) ≤
      objective (twoPrice f g H) x := by
  have hL := selected_cut_lower hx f H a s hLf
  have hR := selected_cut_lower hx g H b t hRg
  have hcut := hx.subtour A hA hpA
  have hm := HalfCuts.objective_mono hx hdom
  have heval : objective (fun u v =>
      ((∑ j ∈ colors f H a s, delta (parityFiber f H j s) u v) +
        ∑ k ∈ colors g H b t, delta (parityFiber g H k t) u v) + delta A u v) x =
      ((∑ j ∈ colors f H a s, cutWeight x (parityFiber f H j s)) +
        ∑ k ∈ colors g H b t, cutWeight x (parityFiber g H k t)) + cutWeight x A := by
    rw [objective_add, objective_add, objective_sum, objective_sum]
    simp_rw [objective_delta hx.symm]
  rw [heval] at hm
  push_cast
  linarith

private theorem base_lower {V J K : Type} [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (f : V → J) (g : V → K) (H : V → ℕ) (a : J) (b : K)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hj : 3 ≤ Fintype.card J) (hk : 3 ≤ Fintype.card K)
    (h : ∀ v, f v = a ∨ g v = b) (s t : ℕ)
    (hs : s = 0 ∨ s = 1) (ht : t = 0 ∨ t = 1) :
    2 * (((colors f H a s).card + (colors g H b t).card : ℕ) : ℝ) ≤
      objective (twoPrice f g H) x := by
  have hLf := selected_cut_lower hx f H a s fun j hj' =>
    color_fiber_proper f g H a b hg hk h j (mem_erase.mp (mem_filter.mp hj').1).1 s
  have hRg := selected_cut_lower hx g H b t fun k hk' =>
    color_fiber_proper g f H b a hf hj (fun v => (h v).symm) k
      (mem_erase.mp (mem_filter.mp hk').1).1 t
  have hdom (u v : V) :
      (∑ j ∈ colors f H a s, delta (parityFiber f H j s) u v) +
        (∑ k ∈ colors g H b t, delta (parityFiber g H k t) u v) ≤
          twoPrice f g H u v :=
    (pointwise_base f g H a b h s t (by omega) (by omega) u v).1
  have hm := HalfCuts.objective_mono hx hdom
  have heval : objective (fun u v =>
      (∑ j ∈ colors f H a s, delta (parityFiber f H j s) u v) +
        ∑ k ∈ colors g H b t, delta (parityFiber g H k t) u v) x =
      (∑ j ∈ colors f H a s, cutWeight x (parityFiber f H j s)) +
        ∑ k ∈ colors g H b t, cutWeight x (parityFiber g H k t) := by
    rw [objective_add, objective_sum, objective_sum]
    simp_rw [objective_delta hx.symm]
  rw [heval] at hm
  push_cast
  linarith

private theorem center_lower {V J K : Type} [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (f : V → J) (g : V → K) (H : V → ℕ) (a : J) (b : K)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hj : 3 ≤ Fintype.card J) (hk : 3 ≤ Fintype.card K)
    (h : ∀ v, f v = a ∨ g v = b) (t : ℕ) (ht : t = 0 ∨ t = 1)
    (hc : (univ.filter fun v => f v = a ∧ g v = b ∧ H v % 2 = t).Nonempty) :
    2 * (((colors f H a t).card + (colors g H b t).card + 1 : ℕ) : ℝ) ≤
      objective (twoPrice f g H) x := by
  let C := univ.filter fun v => f v = a ∧ g v = b ∧ H v % 2 = t
  have hLf : ∀ j ∈ colors f H a t, parityFiber f H j t ≠ univ := fun j hj' =>
    color_fiber_proper f g H a b hg hk h j (mem_erase.mp (mem_filter.mp hj').1).1 t
  have hRg : ∀ k ∈ colors g H b t, parityFiber g H k t ≠ univ := fun k hk' =>
    color_fiber_proper g f H b a hf hj (fun v => (h v).symm) k
      (mem_erase.mp (mem_filter.mp hk').1).1 t
  have hproper : C ≠ univ := by
    obtain ⟨j, hja⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card J) a
    obtain ⟨v, hv⟩ := hf j
    intro heq
    have hvC : v ∈ C := by rw [heq]; exact mem_univ v
    exact hja (hv.symm.trans (mem_filter.mp hvC).2.1)
  apply augmented_lower hx f g H a b t t C hLf hRg hc hproper
  intro u v
  exact (pointwise_base f g H a b h t t (by omega) (by omega) u v).2.1 rfl

private theorem side_lower {V J K : Type} [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (f : V → J) (g : V → K) (H : V → ℕ) (a : J) (b : K)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hj : 3 ≤ Fintype.card J) (hk : 3 ≤ Fintype.card K)
    (h : ∀ v, f v = a ∨ g v = b) (t : ℕ) (ht : t = 0 ∨ t = 1)
    (hc : ¬ (univ.filter fun v => f v = a ∧ g v = b ∧ H v % 2 = t).Nonempty) :
    2 * (((colors f H a (1-t)).card + (colors g H b t).card + 1 : ℕ) : ℝ) ≤
      objective (twoPrice f g H) x := by
  let L := univ.filter fun v => f v ≠ a
  have hLf : ∀ j ∈ colors f H a (1-t), parityFiber f H j (1-t) ≠ univ := fun j hj' =>
    color_fiber_proper f g H a b hg hk h j (mem_erase.mp (mem_filter.mp hj').1).1 (1-t)
  have hRg : ∀ k ∈ colors g H b t, parityFiber g H k t ≠ univ := fun k hk' =>
    color_fiber_proper g f H b a hf hj (fun v => (h v).symm) k
      (mem_erase.mp (mem_filter.mp hk').1).1 t
  have hLnonempty : L.Nonempty := by
    obtain ⟨j, hja⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card J) a
    obtain ⟨v, hv⟩ := hf j
    exact ⟨v, by simp [L, hv, hja]⟩
  have hLproper : L ≠ univ := by
    obtain ⟨k, hkb⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card K) b
    obtain ⟨v, hv⟩ := hg k
    have hfa : f v = a := (h v).resolve_right (by simpa [hv] using hkb)
    intro heq
    have hvL : v ∈ L := by rw [heq]; exact mem_univ v
    exact (mem_filter.mp hvL).2 hfa
  apply augmented_lower hx f g H a b (1-t) t L hLf hRg hLnonempty hLproper
  intro u v
  have hnu : ¬(f u = a ∧ g u = b ∧ H u % 2 = t) := by
    intro hu
    apply hc
    exact ⟨u, by simp [hu]⟩
  have hnv : ¬(f v = a ∧ g v = b ∧ H v % 2 = t) := by
    intro hv
    apply hc
    exact ⟨v, by simp [hv]⟩
  exact (pointwise_base f g H a b h (1-t) t (by omega) (by omega) u v).2.2 rfl
    (by simpa using hnu) (by simpa using hnv)

-- The two extra-cut cases are proved below.

theorem two_lower {V J K : Type} [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (f : V → J) (g : V → K)
    (H : V → ℕ) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hj : 3 ≤ Fintype.card J) (hk : 3 ≤ Fintype.card K)
    (ho : Odd (Fintype.card J)) (he : Even (Fintype.card K)) (a : J) (b : K)
    (h : ∀ v, f v = a ∨ g v = b) :
    (Fintype.card J : ℝ) + Fintype.card K + 1 ≤
      objective (fun u v => ((step f u v + step g u v +
        (step f u v + step g u v + H u + H v) % 2 : ℕ) : ℝ)) x := by
  change _ ≤ objective (twoPrice f g H) x
  obtain ⟨p,hp⟩ := ho
  obtain ⟨q,hq⟩ := he
  have hL := colors_cover f H a hf
  have hR := colors_cover g H b hg
  obtain ⟨t,ht,hrt⟩ : ∃ t, (t = 0 ∨ t = 1) ∧ q ≤ (colors g H b t).card := by
    by_cases h0 : q ≤ (colors g H b 0).card
    · exact ⟨0,Or.inl rfl,h0⟩
    exact ⟨1,Or.inr rfl,by omega⟩
  by_cases hu : ∃ s, (s = 0 ∨ s = 1) ∧ p < (colors f H a s).card
  · obtain ⟨s,hs,hls⟩ := hu
    refine le_trans ?_ (base_lower hx f g H a b hf hg hj hk h s t hs ht)
    norm_cast
    omega
  have hleft (s : ℕ) (hs : s = 0 ∨ s = 1) : p ≤ (colors f H a s).card := by
    have h0 := not_lt.mp (fun hc => hu ⟨0,Or.inl rfl,hc⟩)
    have h1 := not_lt.mp (fun hc => hu ⟨1,Or.inr rfl,hc⟩)
    rcases hs with rfl|rfl <;> omega
  by_cases hc : (univ.filter fun v => f v = a ∧ g v = b ∧ H v % 2 = t).Nonempty
  · refine le_trans ?_ (center_lower hx f g H a b hf hg hj hk h t ht hc)
    have := hleft t ht
    norm_cast
    omega
  refine le_trans ?_ (side_lower hx f g H a b hf hg hj hk h t ht hc)
  have := hleft (1-t) (by omega)
  norm_cast
  omega

#print axioms two_lower

end

end Domino
