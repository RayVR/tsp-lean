import EulerBasis
import FlowOverlap
import RainbowTrails

/-!
# The obstruction to the switch equations

A contradiction in the equations is a binary flow on the initial graph.
It has odd total turn value. It is constant on the star of each usable contact.
At the excluded contact it has zero turn value.
-/

namespace RailBridge.Turns
open Finset Paired Binary
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {p : V → Fin 4 → E} {d : V → ZMod 2}
    {U : V → E → ZMod 2} {x y : E → ZMod 2}

variable {s t : V}

/-- A switch is available only on a shared vertex other than the excluded vertex. -/
def SwitchSolution (g : E → V × V) (p : V → Fin 4 → E) (d : V → ZMod 2)
    (U : V → E → ZMod 2) (s t : V) (x : E → ZMod 2) : Prop :=
  Flow g x ∧ (∀ v, ¬ (contact p d U s v ∧ v ≠ t) → turn p d v x = 0) ∧
    ∀ v, ¬ contact p d U s v → marks p v x = 1

def TurnObstruction (g : E → V × V) (p : V → Fin 4 → E) (d : V → ZMod 2)
    (U : V → E → ZMod 2) (s t : V) (y : E → ZMod 2) : Prop :=
  Flow g y ∧ (∑ v, turn p d v y) = 1 ∧
    ∀ v, contact p d U s v → turn p d v y = 0 ∧ (v ≠ t → marks p v y = 0)

omit [DecidableEq E] [Fintype E] in
private theorem transpose_solve (N : Matrix V V (ZMod 2)) (z : V → ZMod 2)
    (hz : ∀ q, N.mulVec q = 0 → ∑ i, z i * q i = 0) :
    ∃ c : V → ZMod 2, ∀ i, ∑ j, c j * N j i = z i := by
  let L : Module.Dual (ZMod 2) (V → ZMod 2) :=
    { toFun := dotProduct z
      map_add' := dotProduct_add z
      map_smul' := fun c u => dotProduct_smul c z u }
  have hL : L ∈ LinearMap.range N.mulVecLin.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro u hu
    exact hz u (LinearMap.mem_ker.mp hu)
  obtain ⟨φ,hφ⟩ := hL
  refine ⟨fun j => φ (Pi.single j 1),fun i => ?_⟩
  have he : φ (fun j => N j i) = z i := by
    have hh : φ (N.mulVec (Pi.single i 1)) = dotProduct z (Pi.single i 1) :=
      DFunLike.congr_fun hφ (Pi.single i 1)
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite] using hh
  rw [← he,← univ_sum_single (fun j => N j i),map_sum]
  apply sum_congr rfl
  intro j _
  have hs : (Pi.single j (N j i) : V → ZMod 2) = N j i • Pi.single j 1 := by
    ext v
    by_cases hv : v = j <;> simp [Pi.single_apply,hv]
  rw [hs,map_smul,smul_eq_mul,mul_comm]

theorem TurnBasis.exchange (h : TurnBasis g p d U)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v) (i j : V) :
    marks p i (U j) = marks p j (U i) := by
  rw [h.read_marks hp (h j).1]
  simp [(h j).2,mul_ite]

/-- The switch equations have a solution if and only if no odd flow witnesses a contradiction. -/
theorem TurnBasis.switch_iff (h : TurnBasis g p d U)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v) (s t : V) :
    (∃ x, SwitchSolution g p d U s t x) ↔ ¬ ∃ y, TurnObstruction g p d U s t y := by
  classical
  constructor
  · rintro ⟨x,hx,ht,hm⟩ ⟨y,hy,ho,hz⟩
    apply one_ne_zero (α := ZMod 2)
    calc
      1 = ∑ v, turn p d v y := ho.symm
      _ = ∑ v, turn p d v y * marks p v x := by
        apply sum_congr rfl
        intro v _
        by_cases hv : contact p d U s v
        · rw [(hz v hv).1,zero_mul]
        rw [hm v hv,mul_one]
      _ = ∑ v, marks p v y * turn p d v x := turn_symmetry hp d hy hx
      _ = 0 := by
        apply sum_eq_zero
        intro v _
        by_cases hv : contact p d U s v ∧ v ≠ t
        · rw [(hz v hv.1).2 hv.2,zero_mul]
        rw [ht v hv,mul_zero]
  intro hn
  let C := contact p d U s
  let z (v : V) : ZMod 2 := if C v then 0 else 1
  let N : Matrix V V (ZMod 2) :=
    fun j i => if C j ∧ j ≠ t then marks p i (U j) * z i else 0
  have hz (q : V → ZMod 2) (hq : N.mulVec q = 0) : ∑ i, z i * q i = 0 := by
    obtain ⟨y,hy,ht⟩ := h.prescribe (fun i => z i * q i)
    by_contra h1
    apply hn
    refine ⟨y,hy,?_,?_⟩
    · simp_rw [ht]
      exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ h1
    intro v hv
    have hv' : C v := hv
    refine ⟨by simp [ht,z,hv'],fun hvt => ?_⟩
    rw [h.read_marks hp hy]
    simpa only [Matrix.mulVec,dotProduct,N,if_pos (And.intro hv' hvt),mul_assoc,
      ht,Pi.zero_apply] using congrFun hq v
  obtain ⟨c,hc⟩ := transpose_solve N z hz
  obtain ⟨x,hx,ht⟩ := h.prescribe (fun j => if C j ∧ j ≠ t then c j else 0)
  refine ⟨x,hx,fun v hv => (ht v).trans (if_neg hv),?_⟩
  intro i hi
  have hzi : z i = 1 := if_neg hi
  rw [h.read_marks hp hx,← hzi,← hc]
  apply sum_congr rfl
  intro j _
  rw [ht,h.exchange hp j i]
  by_cases hj : C j ∧ j ≠ t <;> simp [N,hj,hzi,mul_comm]

#print axioms TurnBasis.switch_iff
end
end RailBridge.Turns

/-!
# Trail labels in the transition basis

Use the root column as the second bit.
The first bit can change only at usable contacts.
A trail label that differs from its root value would give a nonconstant flow with zero turn values.
-/

namespace RailBridge.Turns
open Finset Paired Binary
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {p : V → Fin 4 → E} {d : V → ZMod 2}
    {U : V → E → ZMod 2} {x y : E → ZMod 2}

variable {s t : V}

theorem TurnBasis.constant (h : TurnBasis g p d U) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (hx : Flow g x) (ht : ∀ v, turn p d v x = 0) : ∀ a b, x a = x b := by
  refine flat_constant hg hl (f := fun v => x (p v 0)) (fun v => star_flat hp hx v (ht v) ?_)
  simp [h.read_marks hp hx,ht]

theorem TurnBasis.at_contact (h : TurnBasis g p d U)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    {v : V} (hv : contact p d U s v) : marks p v (U s) = 1 := by
  have he := (h.contact_symm hp hv).2
  rwa [other,(h s).2,if_neg hv.1.symm,zero_add] at he

private theorem agrees (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (hx : Flow g x) (v : V) (ht : turn p d v x = 0) :
    x (p v (if d v = 0 then 0 else 1)) = x (p v 2) ∧
    x (p v (if d v = 0 then 1 else 0)) = x (p v 3) := by
  have he := flow_stars.mp hx v
  rw [star_four hp] at he
  unfold turn marks at ht
  exact (show ∀ a b c f k : ZMod 2, a+b+c+f = 0 → a+c+k*(a+b) = 0 →
    (if k = 0 then a else b) = c ∧ (if k = 0 then b else a) = f by decide)
    _ _ _ _ _ he ht |>.imp (by rw [apply_ite (p v),apply_ite x]; exact id)
      (by rw [apply_ite (p v),apply_ite x]; exact id)

private theorem zero_trail (h : TurnBasis g p d U) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (hx : Flow g x)
    (hz : ∀ v, v ≠ s → overlap g x (U s) v ≠ 1 → turn p d v x = 0)
    (b : ZMod 2) (u : ZMod 2 → V → ZMod 2)
    (hu : OnTrail g x (U s) (overlap g x (U s)) b u) (hs : u 0 s = u 1 s) :
    ∀ a v, (∃ e ∈ star g v, x e = a ∧ U s e = b) → u a v = u 0 s := by
  let L (e : E) (v : V) := if U s e = b then u (x e) v - u 0 s else 0
  let w (e : E) := L e (g e).1
  have hw (v : V) (e : E) (he : e ∈ star g v) : w e = L e v := by
    by_cases h₁ : (g e).1 = v
    · simp [w,h₁]
    have h₂ : (g e).2 = v := by simpa [Paired.star,h₁] using he
    by_cases he' : U s e = b
    · have hh := sub_eq_zero.mp (hu.1 _ e rfl he')
      simp [w,L,hh,h₂]
    simp [w,L,he']
  have root (e : E) (he : e ∈ star g s) : w e = 0 := by
    rw [hw s e he]
    have hv : u (x e) s = u 0 s := by
      rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (x e) with h|h
      · rw [h]
      rw [h,hs]
    simp [L,hv]
  have mem (v : V) (i : Fin 4) : p v i ∈ star g v :=
    (hp v).2 ▸ mem_image_of_mem _ (mem_univ _)
  have pair (v : V) :
      w (p v (if d v = 0 then 0 else 1)) = w (p v 2) ∧
      w (p v (if d v = 0 then 1 else 0)) = w (p v 3) := by
    by_cases hv : v = s
    · subst v
      simp [fun i => root _ (mem s i)]
    have hy := agrees hp (h s).1 v (d := d) (by rw [(h s).2,if_neg hv])
    have hlab (e f : E) (he : e ∈ star g v) (hf : f ∈ star g v)
        (hb : U s e = U s f) (ha : turn p d v x = 0 → x e = x f) : w e = w f := by
      rw [hw _ _ he,hw _ _ hf]
      have hu' : u (x e) v = u (x f) v := by
        by_cases h0 : overlap g x (U s) v = 1
        · have heq := hu.2 _ h0
          have hz' (a : ZMod 2) : u a v = u 0 v := by
            fin_cases a
            · rfl
            exact heq.symm
          rw [hz' (x e),hz' (x f)]
        rw [ha (hz v hv h0)]
      simp [L,hb,hu']
    exact ⟨hlab _ _ (mem v _) (mem v _) hy.1 (fun h => (agrees hp hx v h).1),
      hlab _ _ (mem v _) (mem v _) hy.2 (fun h => (agrees hp hx v h).2)⟩
  have ht (v : V) : ∑ e ∈ star g v, w e = 0 ∧ turn p d v w = 0 := by
    rw [star_four hp]
    obtain ⟨he,hf⟩ := pair v
    rw [apply_ite (p v),apply_ite w] at he hf
    exact (show ∀ a b c f k : ZMod 2, (if k = 0 then a else b) = c →
      (if k = 0 then b else a) = f → a+b+c+f = 0 ∧ a+c+k*(a+b) = 0 by decide)
      _ _ _ _ _ he hf
  have hf := flow_stars.mpr (fun v => (ht v).1)
  rintro a v ⟨e,he,rfl,hb⟩
  have heq := h.constant hg hl hp hf (fun v => (ht v).2) e (p s 0)
  rw [root _ (mem s 0),hw v e he] at heq
  simp only [L,if_pos hb] at heq
  exact sub_eq_zero.mp heq

/-- A solution of the turn equations gives the three independent rows. -/
theorem SwitchSolution.independent (hs : SwitchSolution g p d U s t x)
    (h : TurnBasis g p d U) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (hst : s ≠ t) : IndependentTriple g s t (fun v => p v 0) (fun v => p v 1)
      (fun i e => decide (triple x (U s) i e = 1)) := by
  obtain ⟨hx,ht,hm⟩ := hs
  have hn : ¬ contact p d U s s := fun ha => ha.1 rfl
  have he (v : V) : overlap g x (U s) v = turn p d v x * marks p v (U s) +
      marks p v x * (if v = s then 1 else 0) := by
    rw [← (h s).2]
    exact (star_pairing hp d hx (h s).1 v).symm
  have hs' : overlap g x (U s) s = 1 := by
    rw [he,ht _ (fun h => hn h.1),hm s hn,if_pos rfl,zero_mul,zero_add,mul_one]
  have ht' : overlap g x (U s) t = 0 := by
    rw [he,ht _ (fun h => h.2 rfl),if_neg hst.symm,zero_mul,mul_zero,add_zero]
  refine (Flow.realizes_overlap (x := x) (h s).1).independent_on_trails hg hx ?_ hs' ht'
    (fun b u hu => zero_trail h hg hl hp hx ?_ b u hu (hu.2 s hs'))
  · intro v
    refine ⟨?_,?_,?_⟩
    · rw [← (hp v).2]
      exact mem_image_of_mem _ (mem_univ _)
    · rw [← (hp v).2]
      exact mem_image_of_mem _ (mem_univ _)
    by_cases hv : contact p d U s v
    · right
      intro h'
      have he' := h.at_contact hp hv
      rw [marks,h',CharTwo.add_self_eq_zero] at he'
      exact zero_ne_one he'
    left
    intro h'
    have he' := hm v hv
    rw [marks,h',CharTwo.add_self_eq_zero] at he'
    exact zero_ne_one he'
  intro v hv hn'
  by_cases h' : contact p d U s v
  · rw [he,h.at_contact hp h',if_neg hv,mul_zero,add_zero,mul_one] at hn'
    exact (show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) _ hn'
  exact ht v (fun h => h' h.1)

/-- Each value of the root column connects all vertices at which it occurs. -/
theorem TurnBasis.connects (h : TurnBasis g p d U) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : ∀ v, Function.Injective (p v) ∧ univ.image (p v) = star g v)
    (s : V) (b : ZMod 2) (z : V → ZMod 2)
    (hz : ∀ e, U s e = b → Binary.diff g z e = 0)
    (v : V) (e : E) (he : e ∈ star g v) (hb : U s e = b) : z v = z s := by
  have hx : Flow g (fun _ => 0) := fun _ => by simp
  have ht (v) (_ : v ≠ s) (_ : overlap g (fun _ => 0) (U s) v ≠ 1) :
      turn p d v (fun _ => 0) = 0 := by simp [turn,marks]
  exact zero_trail h hg hl hp hx ht b (fun _ => z)
    ⟨fun _ i _ hi => hz i hi,fun _ _ => rfl⟩ rfl 0 v ⟨e,he,rfl,hb⟩

#print axioms TurnBasis.connects
#print axioms SwitchSolution.independent
end
end RailBridge.Turns
