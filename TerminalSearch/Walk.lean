import TerminalSearch.Recursion
import TerminalSearch.Sample

/-!
# The cost of a connected repair after identification of the terminals
-/

namespace RailBridge.Paired
open Finset Uniform PairRank
open scoped Classical
noncomputable section

/-- The selected edges and the doubled repair links connect the groups of terminals. -/
theorem terminal_walk {V E W : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W]
    (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f)
    (h3 : ∀ f, boundary g f = 3 → ∀ v : V,
      (∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) →
      2 ≤ ∑ e ∈ univ \ star g v, jump (f (g e).1) (f (g e).2))
    (I : Finset V) (hI : ∀ i ∈ I, (star g i).card = 4)
    (π : V → W) (hi : ∀ i ∈ I, ∀ v, π v = π i → v = i)
    (hF : Iᶜ.Nonempty) :
    ∃ Z R : Finset E, EvenState g Z ∧ R ⊆ Z ∧
      (∀ f : W → Bool, (∀ e ∈ Zᶜ ∪ R, f (π (g e).1) = f (π (g e).2)) →
        ∀ i j, f (π i) = f (π j)) ∧
      3 * (Zᶜ.card + 2 * R.card) + 4 ≤
        Fintype.card E + 2 * I.card + 4 * (Iᶜ.image π).card := by
  let Q := Set.range π
  let q : V → Q := fun x ↦ ⟨π x, x, rfl⟩
  let G : E → Q × Q := fun e ↦ (q (g e).1, q (g e).2)
  let K : Finset Q := I.image q
  have hstar (i : V) (hiI : i ∈ I) : star G (q i) = star g i := by
    ext e
    have h₁ : q (g e).1 = q i ↔ (g e).1 = i := by
      constructor
      · intro h
        exact hi i hiI _ (congrArg Subtype.val h)
      · exact fun h ↦ congrArg q h
    have h₂ : q (g e).2 = q i ↔ (g e).2 = i := by
      constructor
      · intro h
        exact hi i hiI _ (congrArg Subtype.val h)
      · exact fun h ↦ congrArg q h
    simp only [star, mem_filter, mem_univ, true_and, G]
    simp only [h₁, h₂]
  have hq_inj : Set.InjOn q ↑I := by
    intro i hiI j hjI hij
    exact (hi i hiI j (congrArg Subtype.val hij).symm).symm
  have hKcard : K.card = I.card := by
    exact card_image_of_injOn hq_inj
  have hfree_image : Kᶜ.image Subtype.val = Iᶜ.image π := by
    ext w
    constructor
    · intro hw
      obtain ⟨z,hzK,rfl⟩ := mem_image.mp hw
      obtain ⟨v,hv⟩ := z.property
      have hvI : v ∉ I := by
        intro hvI
        have hz : z = q v := Subtype.ext (by exact hv.symm)
        exact (mem_compl.mp hzK) (hz ▸ mem_image_of_mem q hvI)
      exact mem_image.mpr ⟨v,mem_compl.mpr hvI,hv⟩
    · intro hw
      obtain ⟨v,hvI,rfl⟩ := mem_image.mp hw
      have hqK : q v ∈ Kᶜ := by
        rw [mem_compl]
        intro hmem
        obtain ⟨i,hiI,heq⟩ := mem_image.mp hmem
        have hvi : v = i := hi i hiI v (congrArg Subtype.val heq).symm
        exact (mem_compl.mp hvI) (hvi ▸ hiI)
      exact mem_image.mpr ⟨q v,hqK,rfl⟩
  have hKcompl : Kᶜ.card = (Iᶜ.image π).card := by
    rw [← hfree_image, card_image_of_injective _ Subtype.val_injective]
  have hKF : Kᶜ.Nonempty := by
    obtain ⟨v,hvI⟩ := hF
    refine ⟨q v,mem_compl.mpr ?_⟩
    intro hmem
    obtain ⟨i,hiI,heq⟩ := mem_image.mp hmem
    have hvi : v = i := hi i hiI v (congrArg Subtype.val heq).symm
    exact (mem_compl.mp hvI) (hvi ▸ hiI)
  have hGconn : ∀ f : Q → Bool, Flat G univ f → ∀ i j, f i = f j := by
    intro f hf i j
    obtain ⟨x,hx⟩ := i.property
    obtain ⟨y,hy⟩ := j.property
    have hiq : i = q x := Subtype.ext (by exact hx.symm)
    have hjq : j = q y := Subtype.ext (by exact hy.symm)
    rw [hiq,hjq]
    apply Classical.byContradiction
    intro hne
    have hnon : PathSubtour.Nonconstant (fun v ↦ f (q v)) := ⟨x,y,hne⟩
    have hcut := hc _ hnon
    have hzero : boundary g (fun v ↦ f (q v)) = 0 := by
      apply sum_eq_zero
      intro e _
      have heq := hf e (mem_univ e)
      simp only [G] at heq
      simp [jump,heq]
    omega
  have hKdeg : ∀ i ∈ K, (star G i).card = 4 := by
    intro z hz
    obtain ⟨i,hiI,rfl⟩ := mem_image.mp hz
    rw [hstar i hiI, hI i hiI]
  have hKcut : ∀ U ⊆ K, U.Nonempty → 4 ≤ (border G U).card := by
    intro U hUK hUn
    have hproper : U ≠ univ := by
      obtain ⟨z,hz⟩ := hKF
      intro hU
      exact (mem_compl.mp hz) (hUK (hU ▸ mem_univ z))
    have hnon : PathSubtour.Nonconstant (fun z : Q ↦ decide (z ∈ U)) := by
      obtain ⟨i,hiU⟩ := hUn
      have hnot : ¬ univ ⊆ U := fun h ↦ hproper (eq_univ_of_forall fun z ↦ h (mem_univ z))
      obtain ⟨j,_,hjU⟩ := not_subset.mp hnot
      exact ⟨i,j,by simp [hiU,hjU]⟩
    have hqnon : PathSubtour.Nonconstant
        (fun v : V ↦ decide (q v ∈ U)) := by
      obtain ⟨i,j,hij⟩ := hnon
      obtain ⟨x,hx⟩ := i.property
      obtain ⟨y,hy⟩ := j.property
      refine ⟨x,y,?_⟩
      have hiq : i = q x := Subtype.ext (by exact hx.symm)
      have hjq : j = q y := Subtype.ext (by exact hy.symm)
      simpa [← hiq, ← hjq] using hij
    have hthree : 3 ≤ (border G U).card := by
      rw [card_border_eq_boundary]
      simpa [G] using hc _ hqnon
    have heven := quartic_border_even G U (fun z hz ↦ hKdeg z (hUK hz))
    obtain ⟨k,hk⟩ := heven
    omega
  obtain ⟨A,R,L,hRA,hmarks,hunique,hconnect,hbudget⟩ :=
    search_terminal_groups G K hKF hGconn hKdeg hKcut
  let c : ↑L → V := fun j ↦ Classical.choose
    (show ∃ i ∈ I, q i = j.val.1 by
      simpa [K] using (hmarks j.val j.property).1)
  have hcI (j : ↑L) : c j ∈ I := by
    exact (Classical.choose_spec
      (show ∃ i ∈ I, q i = j.val.1 by
        simpa [K] using (hmarks j.val j.property).1)).1
  have hcq (j : ↑L) : q (c j) = j.val.1 := by
    exact (Classical.choose_spec
      (show ∃ i ∈ I, q i = j.val.1 by
        simpa [K] using (hmarks j.val j.property).1)).2
  let M : ↑L → Finset E := fun j ↦ j.val.2
  have hm : ∀ j, M j ⊆ star g (c j) ∧ (M j).card = 2 := by
    intro j
    have hj := hmarks j.val j.property
    refine ⟨?_,hj.2.2.1⟩
    rw [← hstar (c j) (hcI j), hcq j]
    exact hj.2.1
  have hdis : ∀ i j, i ≠ j → c i = c j → Disjoint (M i) (M j) := by
    intro i j hij hcij
    exfalso
    apply hij
    apply Subtype.ext
    apply hunique i.val i.property j.val j.property
    rw [← hcq i, ← hcq j, hcij]
  have hdeg : ∀ j, (star g (c j)).card = 4 := fun j ↦ hI _ (hcI j)
  have hMA : ∀ j, M j ⊆ A := fun j ↦ (hmarks j.val j.property).2.2.2
  obtain ⟨Z,hZe,hhit,hprice⟩ :=
    terminal_sample g hl hc h3 c M hm hdis hdeg A R hMA hRA
  let R' := R ∩ Z
  refine ⟨Z,R',hZe,inter_subset_right,?_,?_⟩
  · intro f hf i j
    let fq : Q → Bool := fun z ↦ f z.val
    have hflatZ : Flat G Zᶜ fq := by
      intro e he
      exact hf e (mem_union_left R' he)
    have hflatR : Flat G R' fq := by
      intro e he
      exact hf e (mem_union_right Zᶜ he)
    have hflatAllR : Flat G R fq := by
      intro e he
      by_cases heZ : e ∈ Z
      · exact hflatR e (mem_inter.mpr ⟨he,heZ⟩)
      · exact hflatZ e (mem_compl.mpr heZ)
    have hevenC : ∀ z ∈ K, Even (Zᶜ ∩ star G z).card := by
      intro z hz
      obtain ⟨v,hvI,rfl⟩ := mem_image.mp hz
      rw [hstar v hvI]
      have he := CycleMidpoint.degree_even hZe v
      have hpart : Zᶜ ∩ star g v = star g v \ (Z ∩ star g v) := by
        ext e
        simp [and_comm]
      rw [hpart, card_sdiff inter_subset_right, hI v hvI]
      obtain ⟨k,hk⟩ := he
      use 2 - k
      omega
    have hmarkC : ∀ j ∈ L, (Zᶜ ∩ j.2).Nonempty := by
      intro j hj
      exact hhit ⟨j,hj⟩
    have hall := hconnect Zᶜ hevenC hmarkC fq hflatZ hflatAllR
    exact hall (q i) (q j)
  · dsimp only [R']
    calc
      3 * (Zᶜ.card + 2 * (R ∩ Z).card) + 4 ≤
          Fintype.card E + (A.card + 2 * R.card + 4) := by omega
      _ ≤ Fintype.card E + (2 * K.card + 4 * Kᶜ.card) := by omega
      _ = Fintype.card E + 2 * I.card + 4 * (Iᶜ.image π).card := by
        rw [hKcard,hKcompl]
        omega

#print axioms terminal_walk

end
end RailBridge.Paired
