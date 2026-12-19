import SocketUnit
import SquareMoves

/-!
# Edge masks for mixed caps

The masks remove one complete square or triangle contribution from a cut.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} [Fintype V] [DecidableEq V]
  {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}

def edgeMask (E : Finset (V × V)) (f : V → Bool) (u w : V) : ℝ :=
  if (u,w) ∈ E then fee f u w else 0

def squareEdges (v : I × Bool × Bool → V) (i : I) : Finset (V × V) :=
  (univ.image fun p : Bool × Bool => (v (i,p),v (i,next p))) ∪
    (univ.image fun p : Bool × Bool => (v (i,next p),v (i,p)))

def triangleEdges (t : T × Fin 3 → V) (i : T) : Finset (V × V) :=
  ((univ.product univ).filter fun p : Fin 3 × Fin 3 => p.1 ≠ p.2).image
    fun p => (t (i,p.1),t (i,p.2))

def unitEdges (u w : V) : Finset (V × V) := {(u,w),(w,u)}

omit [Fintype V] in
theorem edgeMask_nonneg (E : Finset (V × V)) (f : V → Bool) (u w : V) :
    0 ≤ edgeMask E f u w := by
  unfold edgeMask
  split
  · exact fee_nonneg _ _ _
  · rfl

omit [Fintype V] in
theorem edgeMask_le (E : Finset (V × V)) (f : V → Bool) (u w : V) :
    edgeMask E f u w ≤ fee f u w := by
  unfold edgeMask
  split
  · rfl
  · exact fee_nonneg _ _ _

private theorem objective_edgeMask (E : Finset (V × V)) (f : V → Bool) :
    objective (edgeMask E f) x =
      (1 / 2 : ℝ) * ∑ e ∈ E, fee f e.1 e.2 * x e.1 e.2 := by
  unfold objective edgeMask
  congr 1
  rw [← Fintype.sum_prod_type (fun e : V × V =>
    (if e ∈ E then fee f e.1 e.2 else 0) * x e.1 e.2)]
  simp only [ite_mul,zero_mul]
  rw [← sum_filter]
  simp

theorem Mixed.objective_squareMask (h : Mixed v t x) (f : V → Bool) (i : I) :
    objective (edgeMask (squareEdges v i) f) x = share (view v f i) := by
  rw [objective_edgeMask]
  unfold squareEdges
  have hd : Disjoint
      (univ.image fun p : Bool × Bool => (v (i,p),v (i,next p)))
      (univ.image fun p : Bool × Bool => (v (i,next p),v (i,p))) := by
    rw [disjoint_left]
    intro e he₁ he₂
    obtain ⟨p,_,rfl⟩ := mem_image.mp he₁
    obtain ⟨q,_,heq⟩ := mem_image.mp he₂
    have hpq : (i,p) = (i,next q) := h.injective (Prod.ext_iff.mp heq).1.symm
    have hqp : (i,next p) = (i,q) := h.injective (Prod.ext_iff.mp heq).2.symm
    have hp : p = next q := congrArg Prod.snd hpq
    have hq : next p = q := congrArg Prod.snd hqp
    subst p
    rcases q with ⟨a,b⟩
    cases a <;> cases b <;> simp [next] at hq
  rw [sum_union hd,sum_image,sum_image]
  · simp only [h.half, h.feasible.symm, part_fee, share, view]
    simp_rw [fee_symm f]
    rw [← sum_mul]
    change _ = (1 / 2 : ℝ) * ∑ p, fee f (v (i,p)) (v (i,next p))
    ring
  · intro p _ q _ he
    exact congrArg Prod.snd (h.injective (Prod.ext_iff.mp he).2)
  · intro p _ q _ he
    exact congrArg Prod.snd (h.injective (Prod.ext_iff.mp he).1)

theorem Mixed.objective_triangleMask (h : Mixed v t x) (f : V → Bool) (i : T)
    (hf : ∃ p q : Fin 3, f (t (i,p)) ≠ f (t (i,q))) :
    objective (edgeMask (triangleEdges t i) f) x = 1 := by
  rw [objective_edgeMask]
  unfold triangleEdges
  rw [sum_image]
  · simp only [mem_filter,mem_product,mem_univ,true_and]
    have hc : ∀ c : Fin 3 → Bool, (∃ p q, c p ≠ c q) →
        (∑ p ∈ (univ.product univ).filter fun p : Fin 3 × Fin 3 => p.1 ≠ p.2,
          fee c p.1 p.2) = 4 := by
      intro c hc
      have hs : (univ.product univ).filter (fun p : Fin 3 × Fin 3 => p.1 ≠ p.2) =
          {(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)} := by decide
      rw [hs]
      cases h₀ : c 0 <;> cases h₁ : c 1 <;> cases h₂ : c 2 <;>
        simp [fee,h₀,h₁,h₂] at hc ⊢ <;> try norm_num
      all_goals
        exfalso
        obtain ⟨p,q,hpq⟩ := hc
        fin_cases p <;> fin_cases q <;> simp_all
    rw [sum_congr rfl (fun p hp => by
      rw [h.tri i p.1 p.2 (mem_filter.mp hp).2])]
    change (1 / 2 : ℝ) *
      ∑ p ∈ (univ.product univ).filter (fun p : Fin 3 × Fin 3 => p.1 ≠ p.2),
        fee (fun q => f (t (i,q))) p.1 p.2 * (1 / 2) = 1
    rw [show (∑ p ∈ (univ.product univ).filter
        (fun p : Fin 3 × Fin 3 => p.1 ≠ p.2),
        fee (fun q => f (t (i,q))) p.1 p.2 * (1 / 2 : ℝ)) =
        (1 / 2) * ∑ p ∈ (univ.product univ).filter
          (fun p : Fin 3 × Fin 3 => p.1 ≠ p.2),
          fee (fun q => f (t (i,q))) p.1 p.2 by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring]
    rw [hc (fun p => f (t (i,p))) hf]
    norm_num
  intro p hp q hq he
  have hec := Prod.ext_iff.mp he
  have he₁ := h.unique hec.1
  have he₂ := h.unique hec.2
  exact Prod.ext (congrArg (fun z : T × Fin 3 => z.2) he₁)
    (congrArg (fun z : T × Fin 3 => z.2) he₂)

theorem objective_unitMask (hs : ∀ a b, x a b = x b a) (f : V → Bool)
    {u w : V} (hne : u ≠ w) :
    objective (edgeMask (unitEdges u w) f) x = fee f u w * x u w := by
  rw [objective_edgeMask]
  simp [unitEdges,hne,hs w u,fee_symm f w u]
  ring

theorem Mixed.squareEdges_value (h : Mixed v t x) (i : I) {u w : V}
    (he : (u,w) ∈ squareEdges v i) : x u w = 1 / 2 := by
  rcases mem_union.mp he with he | he
  · obtain ⟨p,_,hep⟩ := mem_image.mp he
    have ha : v (i,p) = u := congrArg Prod.fst hep
    have hb : v (i,next p) = w := congrArg Prod.snd hep
    simpa [ha,hb] using h.half i p
  · obtain ⟨p,_,hep⟩ := mem_image.mp he
    have ha : v (i,next p) = u := congrArg Prod.fst hep
    have hb : v (i,p) = w := congrArg Prod.snd hep
    simpa [ha,hb,h.feasible.symm] using h.half i p

theorem Mixed.squareEdges_disjoint (h : Mixed v t x) {i j : I} (hij : i ≠ j) :
    Disjoint (squareEdges v j) (squareEdges v i) := by
  rw [disjoint_left]
  intro e hej hei
  rcases mem_union.mp hej with hej | hej <;> rcases mem_image.mp hej with ⟨p,_,hep⟩ <;>
    rcases mem_union.mp hei with hei | hei <;> rcases mem_image.mp hei with ⟨q,_,heq⟩
  all_goals
    have hv := h.injective ((Prod.ext_iff.mp hep).1.trans (Prod.ext_iff.mp heq).1.symm)
    exact hij ((congrArg Prod.fst hv).symm)

theorem Mixed.triangle_square_disjoint (h : Mixed v t x) (j : T) (i : I) :
    Disjoint (triangleEdges t j) (squareEdges v i) := by
  rw [disjoint_left]
  intro e hej hei
  obtain ⟨p,_,hep⟩ := mem_image.mp hej
  rcases mem_union.mp hei with hei | hei <;> obtain ⟨q,_,heq⟩ := mem_image.mp hei
  · exact h.apart (i,q) (j,p.1)
      ((Prod.ext_iff.mp heq).1.trans (Prod.ext_iff.mp hep).1.symm)
  · exact h.apart (i,next q) (j,p.1)
      ((Prod.ext_iff.mp heq).1.trans (Prod.ext_iff.mp hep).1.symm)

theorem Mixed.unit_square_disjoint (h : Mixed v t x) (hn : 3 ≤ Fintype.card V)
    {u w : V} (hunit : 1 ≤ x u w) (i : I) :
    Disjoint (unitEdges u w) (squareEdges v i) := by
  rw [disjoint_left]
  intro e heunit hesq
  have hv := h.squareEdges_value i hesq
  simp only [unitEdges,mem_insert,mem_singleton] at heunit
  rcases heunit with rfl | rfl
  · rw [h.unit_value hn hunit] at hv
    norm_num at hv
  · rw [h.feasible.symm,h.unit_value hn hunit] at hv
    norm_num at hv

omit [Fintype V] in
theorem squareEdges_symm (i : I) {u w : V} :
    (u,w) ∈ squareEdges v i ↔ (w,u) ∈ squareEdges v i := by
  simp only [squareEdges,mem_union,mem_image,mem_univ,true_and]
  constructor <;> rintro (⟨p,hp⟩ | ⟨p,hp⟩)
  · exact Or.inr ⟨p,Prod.ext (Prod.ext_iff.mp hp).2 (Prod.ext_iff.mp hp).1⟩
  · exact Or.inl ⟨p,Prod.ext (Prod.ext_iff.mp hp).2 (Prod.ext_iff.mp hp).1⟩
  · exact Or.inr ⟨p,Prod.ext (Prod.ext_iff.mp hp).2 (Prod.ext_iff.mp hp).1⟩
  · exact Or.inl ⟨p,Prod.ext (Prod.ext_iff.mp hp).2 (Prod.ext_iff.mp hp).1⟩

omit [Fintype V] in
theorem triangleEdges_symm (i : T) {u w : V} :
    (u,w) ∈ triangleEdges t i ↔ (w,u) ∈ triangleEdges t i := by
  constructor <;> rintro hu
  · obtain ⟨p,hp,he⟩ := mem_image.mp hu
    have he' := Prod.ext_iff.mp he
    exact mem_image.mpr ⟨(p.2,p.1),mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,(mem_filter.mp hp).2.symm⟩,
        Prod.ext he'.2 he'.1⟩
  · obtain ⟨p,hp,he⟩ := mem_image.mp hu
    have he' := Prod.ext_iff.mp he
    exact mem_image.mpr ⟨(p.2,p.1),mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,(mem_filter.mp hp).2.symm⟩,
        Prod.ext he'.2 he'.1⟩

theorem Mixed.crossing_mem_component (h : Mixed v t x) (f : V → Bool) (i : I)
    (E : Finset (V × V)) (hd : Disjoint E (squareEdges v i))
    (hE : objective (edgeMask E f) x = 1) (hf : price x f = 2)
    (hi : share (view v f i) = 1) {u w : V} (hx : 0 < x u w)
    (hfw : f u ≠ f w) : (u,w) ∈ E ∪ squareEdges v i := by
  let F := E ∪ squareEdges v i
  have hF : objective (edgeMask F f) x = 2 := by
    rw [objective_edgeMask]
    unfold F
    rw [sum_union hd]
    have hEi := objective_edgeMask (x := x) E f
    have hSi := h.objective_squareMask f i
    rw [hE] at hEi
    rw [hi] at hSi
    rw [objective_edgeMask] at hSi
    linarith
  have hz : objective (fun a b => fee f a b - edgeMask F f a b) x = 0 := by
    change objective (fee f) x = 2 at hf
    unfold objective at hf hF ⊢
    simp only [sub_mul,sum_sub_distrib]
    linarith
  have hterm : (fee f u w - edgeMask F f u w) * x u w = 0 := by
    unfold objective at hz
    have hsum : ∑ a, ∑ b, (fee f a b - edgeMask F f a b) * x a b = 0 := by
      linarith
    have hn (a b : V) : 0 ≤ (fee f a b - edgeMask F f a b) * x a b :=
      mul_nonneg (sub_nonneg.mpr (edgeMask_le F f a b)) (h.feasible.nonneg a b)
    have ha := (sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ => hn a b).mp hsum u
      (mem_univ u)
    exact (sum_eq_zero_iff_of_nonneg fun b _ => hn u b).mp ha w (mem_univ w)
  have hm : edgeMask F f u w = 1 := by
    rw [fee,if_pos hfw] at hterm
    rcases mul_eq_zero.mp hterm with he | he
    · linarith
    · linarith
  unfold edgeMask at hm
  split at hm
  · assumption
  · norm_num at hm

#print axioms Mixed.objective_squareMask
#print axioms Mixed.objective_triangleMask
#print axioms Mixed.crossing_mem_component

end
end SquareAxes
