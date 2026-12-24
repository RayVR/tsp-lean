import BranchRows.Base
import UniformRank.Moments

/-!
# Uniform states at a six-edge star

Five bits specify an even state on a six-edge star.
After a global color change, four relative bits suffice.
The uniform parity law gives each four-bit relative state the same mass.
-/

namespace RailBridge.Branch
open Finset Paired Uniform
open scoped Classical
noncomputable section

abbrev FourBits := Bool × Bool × Bool × Bool

def nibble (f : Hub → Bool) : FourBits :=
  (f (false,1) ^^ f (false,0), f (false,2) ^^ f (false,0),
    f (true,0) ^^ f (false,0), f (true,1) ^^ f (false,0))

private def xorFour (a b c d : Bool) : Bool :=
  Bool.xor (Bool.xor (Bool.xor a b) c) d

def completedNibble : FourBits → Hub → Bool
  | (a,b,c,d), v =>
      if v = (false,0) then false
      else if v = (false,1) then a
      else if v = (false,2) then b
      else if v = (true,0) then c
      else if v = (true,1) then d
      else xorFour a b c d

private theorem even_six (f : Hub → Bool) (h : Even (∑ v, (f v).toNat)) :
    (f (true,2) ^^ f (false,0)) = xorFour
      (f (false,1) ^^ f (false,0)) (f (false,2) ^^ f (false,0))
      (f (true,0) ^^ f (false,0)) (f (true,1) ^^ f (false,0)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three] at h
  cases h0 : f (false,0) <;> cases h1 : f (false,1) <;>
    cases h2 : f (false,2) <;> cases h3 : f (true,0) <;>
    cases h4 : f (true,1) <;> cases h5 : f (true,2) <;>
    norm_num [h0,h1,h2,h3,h4,h5,xorFour,even_iff_two_dvd] at h ⊢

/-- The normalized six-bit word is the completion of its four relative bits. -/
theorem normalized_eq_completed (f : Hub → Bool)
    (h : Even (∑ v, (f v).toNat)) :
    (fun v => f v ^^ f (false,0)) = completedNibble (nibble f) := by
  funext v
  rcases v with ⟨i,j⟩
  cases i
  · fin_cases j <;> simp [completedNibble,nibble]
  · fin_cases j
    · simp [completedNibble,nibble]
    · simp [completedNibble,nibble]
    · simpa [completedNibble,nibble] using even_six f h

private def nibbleXor : FourBits → FourBits → FourBits
  | (a,b,c,d), (e,f,g,h) => (a ^^ e,b ^^ f,c ^^ g,d ^^ h)

private def nibbleXorEquiv (a : FourBits) : FourBits ≃ FourBits where
  toFun := nibbleXor a
  invFun := nibbleXor a
  left_inv := by
    rintro ⟨b,c,d,e⟩
    rcases a with ⟨f,g,h,i⟩
    simp [nibbleXor]
  right_inv := by
    rintro ⟨b,c,d,e⟩
    rcases a with ⟨f,g,h,i⟩
    simp [nibbleXor]

private theorem nibble_xor (f q : Hub → Bool) :
    nibble (fun v => f v ^^ q v) = nibbleXor (nibble f) (nibble q) := by
  simp [nibble,nibbleXor,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

private theorem nibble_completed (y : FourBits) : nibble (completedNibble y) = y := by
  rcases y with ⟨a,b,c,d⟩
  simp [nibble,completedNibble]

private theorem boundary_eq_crossing
    {B E : Type} [Fintype E] {g : E → B × B} (f : B → Bool) :
    boundary g f = (univ.filter fun e => f (g e).1 ≠ f (g e).2).card := by
  rw [boundary,card_eq_sum_ones,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : f (g e).1 = f (g e).2 <;> simp [jump,h]

private theorem parity_bits_of_even
    {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {g : E → B × B} {Y : Finset E} (hy : EvenState g Y) :
    Parity g (fun e => decide (e ∈ Y)) := by
  intro v
  have h := even_inter_border hy {v}
  have he : Uniform.border g {v} = Paired.star g v := by
    ext e
    simp [Paired.star,Uniform.border,decide_eq_decide]
  rw [he,inter_comm] at h
  have ha : Paired.star g v ∩ Y = (Paired.star g v).filter fun e => e ∈ Y := by
    ext
    simp
  rw [ha,card_filter] at h
  convert h using 1
  exact sum_congr rfl fun e _ => by by_cases heY : e ∈ Y <;> simp [heY]

private theorem five_complement_connected
    {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {g : E → B × B}
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary g f)
    (u : Hub → E) (hu : Function.Injective u) :
    Connected g (univ \ ((univ.erase (true,2)).image u)) := by
  let P := (univ.erase (true,2)).image u
  have hP : P.card = 5 := by
    rw [card_image_of_injective _ hu,card_erase_of_mem (mem_univ _)]
    decide
  intro f hf a b
  by_contra hab
  have hcut := hc f ⟨a,b,hab⟩
  have hsub : (univ.filter fun e => f (g e).1 ≠ f (g e).2) ⊆ P := by
    intro e he
    by_contra heP
    exact (mem_filter.mp he).2 (hf e (mem_sdiff.mpr ⟨mem_univ _,heP⟩))
  rw [boundary_eq_crossing] at hcut
  have hcard := card_le_card hsub
  rw [hP] at hcard
  omega

private theorem nibble_toggle
    {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {g : E → B × B}
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary g f)
    (b : B) (u : Hub → E) (hu : Function.Injective u)
    (hs : univ.image u = star g b) (y : FourBits) :
    ∃ q : E → Bool, Parity g q ∧ q ∘ u = completedNibble y := by
  let A : Finset Hub := univ.erase (true,2)
  let P : Finset E := A.image u
  let R : Finset E := (A.filter fun v => completedNibble y v = true).image u
  let T : Finset E := univ \ P
  have hR : R ⊆ P := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact mem_image_of_mem u (filter_subset _ _ hv)
  have hRT : Disjoint R T :=
    disjoint_left.mpr fun e heR heT => (mem_sdiff.mp heT).2 (hR heR)
  have hconn : Connected g T := five_complement_connected hc u hu
  obtain ⟨Y,hRY,hY,hEven⟩ := free_correction R T hRT
    (odd_connection R T (fun f hf i j _ _ => hconn f hf i j))
  let q : E → Bool := fun e => decide (e ∈ Y)
  have hq : Parity g q := by
    simpa only [q] using parity_bits_of_even hEven
  have hprescribed (v : Hub) (hv : v ≠ (true,2)) :
      q (u v) = completedNibble y v := by
    have hvA : v ∈ A := by simp [A,hv]
    have huvP : u v ∈ P := mem_image_of_mem u hvA
    have hmem : u v ∈ Y ↔ u v ∈ R := by
      constructor
      · intro hYv
        exact (mem_union.mp (hY hYv)).resolve_right fun hTv =>
          (mem_sdiff.mp hTv).2 huvP
      · exact fun hRv => hRY hRv
    have hRmem : u v ∈ R ↔ completedNibble y v = true := by
      simp [R,hu.eq_iff,hvA]
    change decide (u v ∈ Y) = completedNibble y v
    by_cases hYv : u v ∈ Y
    · have htrue : completedNibble y v = true := hRmem.mp (hmem.mp hYv)
      simp [hYv,htrue]
    · have hRv : u v ∉ R := fun h => hYv (hmem.mpr h)
      have hfalse : completedNibble y v = false := by
        apply Bool.eq_false_of_not_eq_true
        exact fun h => hRv (hRmem.mpr h)
      simp [hYv,hfalse]
  have hbase : q (u (false,0)) = false := by
    simpa [completedNibble] using hprescribed (false,0) (by decide)
  have hnibble : nibble (q ∘ u) = y := by
    rcases y with ⟨a,c,d,e⟩
    simp [nibble,hprescribed,completedNibble]
  have heven : Even (∑ v, ((q ∘ u) v).toNat) := by
    have hsum : (∑ v : Hub, (q (u v)).toNat) =
        ∑ e ∈ star g b, (q e).toNat := by
      rw [← hs,sum_image hu.injOn]
    change Even (∑ v : Hub, (q (u v)).toNat)
    rw [hsum]
    exact hq b
  have hcomplete := normalized_eq_completed (q ∘ u) heven
  refine ⟨q,hq,?_⟩
  simpa only [Function.comp_apply,hbase,Bool.xor_false,hnibble] using hcomplete

/-- Each four-bit relative state has the same mass under the uniform parity law. -/
theorem mean_nibble
    {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {g : E → B × B}
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary g f)
    (b : B) (u : Hub → E) (hu : Function.Injective u)
    (hs : univ.image u = star g b) (f : FourBits → ℝ) :
    (∑ x : EvenColors g, f (nibble (x.val ∘ u))) =
      (Fintype.card (EvenColors g) : ℝ) * (∑ y, f y) / 16 := by
  have hshift (y : FourBits) :
      (∑ x : EvenColors g, f (nibbleXor (nibble (x.val ∘ u)) y)) =
        ∑ x : EvenColors g, f (nibble (x.val ∘ u)) := by
    obtain ⟨q,hq,hword⟩ := nibble_toggle hc b u hu hs y
    have hqNibble : nibble (q ∘ u) = y := by rw [hword,nibble_completed]
    have hsum := EvenColors.sum_change q hq
      (fun x => f (nibble (x ∘ u)))
    calc
      _ = ∑ x : EvenColors g,
          f (nibble ((fun e => x.val e ^^ q e) ∘ u)) := by
        refine sum_congr rfl fun x _ => congrArg f ?_
        change nibbleXor (nibble (x.val ∘ u)) y =
          nibble (fun v => (x.val ∘ u) v ^^ (q ∘ u) v)
        rw [nibble_xor,hqNibble]
      _ = _ := hsum
  let A := ∑ x : EvenColors g, f (nibble (x.val ∘ u))
  have htotal : (16 : ℝ) * A =
      (Fintype.card (EvenColors g) : ℝ) * ∑ y : FourBits, f y := by
    calc
      (16 : ℝ) * A = ∑ _y : FourBits, A := by simp [FourBits,A]
      _ = ∑ y : FourBits,
          ∑ x : EvenColors g, f (nibbleXor (nibble (x.val ∘ u)) y) := by
        exact sum_congr rfl fun y _ => (hshift y).symm
      _ = ∑ x : EvenColors g,
          ∑ y : FourBits, f (nibbleXor (nibble (x.val ∘ u)) y) := sum_comm
      _ = ∑ _x : EvenColors g, ∑ y : FourBits, f y := by
        refine sum_congr rfl fun x _ => ?_
        exact Equiv.sum_comp (nibbleXorEquiv (nibble (x.val ∘ u))) f
      _ = _ := by simp
  change A = _
  linarith

#print axioms normalized_eq_completed
#print axioms mean_nibble
end
end RailBridge.Branch
