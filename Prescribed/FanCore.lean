import Prescribed.Touch
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import CycleMidpoint.Reachability

namespace RailBridge.Paired

open Finset
open SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

structure Tripod (G : SimpleGraph V) (s u p : V) where
  center : V
  toS : G.Walk center s
  toU : G.Walk center u
  toP : G.Walk center p
  pathS : toS.IsPath
  pathU : toU.IsPath
  pathP : toP.IsPath
  meetSU : ∀ v ∈ toS.support, v ∈ toU.support → v = center
  meetSP : ∀ v ∈ toS.support, v ∈ toP.support → v = center
  meetUP : ∀ v ∈ toU.support, v ∈ toP.support → v = center

omit [Fintype V] [DecidableEq V] in
private theorem isPath_append {G : SimpleGraph V} {a b c : V}
    {A : G.Walk a b} {B : G.Walk b c}
    (hA : A.IsPath) (hB : B.IsPath)
    (hmeet : ∀ v ∈ A.support, v ∈ B.support → v = b) :
    (A.append B).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hA.support_nodup, hB.support_nodup.tail, ?_⟩
  rw [List.disjoint_left]
  intro v hvA hvB
  have hvB' : v ∈ B.support := List.mem_of_mem_tail hvB
  have hvb : v = b := hmeet v hvA hvB'
  subst v
  have hn : (b :: B.support.tail).Nodup := by
    rw [← Walk.support_eq_cons B]
    exact hB.support_nodup
  exact hn.not_mem hvB

omit [Fintype V] in
private theorem path_take_drop_meet {G : SimpleGraph V} {a b x : V}
    {A : G.Walk a b} (hA : A.IsPath) (hx : x ∈ A.support)
    {v : V} (hv₁ : v ∈ (A.takeUntil x hx).support)
    (hv₂ : v ∈ (A.dropUntil x hx).support) : v = x := by
  by_contra hvx
  have hv₂' : v ∈ (A.dropUntil x hx).support.tail := by
    rw [Walk.support_eq_cons] at hv₂
    exact (List.mem_cons.mp hv₂).resolve_left hvx
  rw [← A.take_spec hx, Walk.isPath_def, Walk.support_append,
    List.nodup_append] at hA
  exact List.disjoint_left.mp hA.2.2 hv₁ hv₂'

omit [Fintype V] in
private theorem path_start_not_mem_drop {G : SimpleGraph V} {a b x : V}
    {A : G.Walk a b} (hA : A.IsPath) (hx : x ∈ A.support) (hax : a ≠ x) :
    a ∉ (A.dropUntil x hx).support := by
  intro ha
  exact hax (path_take_drop_meet hA hx (A.takeUntil x hx).start_mem_support ha)

private def ArmSystem (G : SimpleGraph V) (s u p : V) (n : ℕ) : Prop :=
  ∃ (c : V) (S : G.Walk c s) (U : G.Walk c u) (P : G.Walk c p),
    S.IsPath ∧ U.IsPath ∧ P.IsPath ∧ S.length + U.length + P.length = n

omit [Fintype V] in
private theorem arm_system_exists (G : SimpleGraph V) (hG : G.Connected) (s u p : V) :
    ∃ n, ArmSystem G s u p n := by
  let S : G.Walk s s := .nil
  let U : G.Walk s u := (hG s u).some.toPath
  let P : G.Walk s p := (hG s p).some.toPath
  have hS : S.IsPath := .nil
  have hU : U.IsPath := by
    dsimp only [U]
    exact Path.isPath _
  have hP : P.IsPath := by
    dsimp only [P]
    exact Path.isPath _
  exact ⟨S.length + U.length + P.length, s, S, U, P, hS, hU, hP, rfl⟩

omit [Fintype V] in
private theorem minimal_arm_system
    (G : SimpleGraph V) (hG : G.Connected) (s u p : V) :
    ∃ (c : V) (S : G.Walk c s) (U : G.Walk c u) (P : G.Walk c p),
      S.IsPath ∧ U.IsPath ∧ P.IsPath ∧
      ∀ (d : V) (A : G.Walk d s) (B : G.Walk d u) (C : G.Walk d p),
        A.IsPath → B.IsPath → C.IsPath →
        S.length + U.length + P.length ≤ A.length + B.length + C.length := by
  let n := Nat.find (arm_system_exists G hG s u p)
  obtain ⟨c, S, U, P, hS, hU, hP, hlen⟩ := Nat.find_spec (arm_system_exists G hG s u p)
  refine ⟨c, S, U, P, hS, hU, hP, ?_⟩
  intro d A B C hA hB hC
  rw [hlen]
  exact Nat.find_min' (arm_system_exists G hG s u p)
    ⟨d, A, B, C, hA, hB, hC, rfl⟩

omit [Fintype V] in
private theorem minimal_meet
    {G : SimpleGraph V} {s u p c : V}
    {S : G.Walk c s} {U : G.Walk c u} {P : G.Walk c p}
    (hS : S.IsPath) (hU : U.IsPath)
    (hmin : ∀ (d : V) (A : G.Walk d s) (B : G.Walk d u) (C : G.Walk d p),
      A.IsPath → B.IsPath → C.IsPath →
      S.length + U.length + P.length ≤ A.length + B.length + C.length)
    {x : V} (hxS : x ∈ S.support) (hxU : x ∈ U.support) : x = c := by
  by_contra hxc
  let A := S.dropUntil x hxS
  let B := U.dropUntil x hxU
  let C : G.Walk x p := ((S.takeUntil x hxS).reverse.append P).toPath
  have hA : A.IsPath := hS.dropUntil hxS
  have hB : B.IsPath := hU.dropUntil hxU
  have hC : C.IsPath := by
    dsimp only [C]
    exact Path.isPath _
  have hbound := hmin x A B C hA hB hC
  have hSlen := congrArg Walk.length (S.take_spec hxS)
  have hUlen := congrArg Walk.length (U.take_spec hxU)
  simp only [Walk.length_append] at hSlen hUlen
  have hClen : C.length ≤ (S.takeUntil x hxS).length + P.length := by
    simpa only [C, Walk.length_append, Walk.length_reverse] using
      Walk.length_bypass_le ((S.takeUntil x hxS).reverse.append P)
  have hUpos : 0 < (U.takeUntil x hxU).length := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hxc (Walk.eq_of_length_eq_zero hz).symm
  dsimp only [A, B] at hbound
  omega

omit [Fintype V] in
theorem exists_tripod (G : SimpleGraph V) (hG : G.Connected) (s u p : V) :
    Nonempty (Tripod G s u p) := by
  obtain ⟨c, S, U, P, hS, hU, hP, hmin⟩ := minimal_arm_system G hG s u p
  have hSU : ∀ v ∈ S.support, v ∈ U.support → v = c :=
    fun _ hvS hvU ↦ minimal_meet hS hU hmin hvS hvU
  have hSP : ∀ v ∈ S.support, v ∈ P.support → v = c := by
    intro v hvS hvP
    have hmin' (d : V) (A : G.Walk d s) (B : G.Walk d p) (C : G.Walk d u)
        (hA : A.IsPath) (hB : B.IsPath) (hC : C.IsPath) :
        S.length + P.length + U.length ≤ A.length + B.length + C.length := by
      have h := hmin d A C B hA hC hB
      omega
    exact minimal_meet hS hP hmin' hvS hvP
  have hUP : ∀ v ∈ U.support, v ∈ P.support → v = c := by
    intro v hvU hvP
    have hmin' (d : V) (A : G.Walk d u) (B : G.Walk d p) (C : G.Walk d s)
        (hA : A.IsPath) (hB : B.IsPath) (hC : C.IsPath) :
        U.length + P.length + S.length ≤ A.length + B.length + C.length := by
      have h := hmin d C A B hC hA hB
      omega
    exact minimal_meet hU hP hmin' hvU hvP
  exact ⟨⟨c, S, U, P, hS, hU, hP, hSU, hSP, hUP⟩⟩

private def TripodLength {G : SimpleGraph V} {s u p : V} (T : Tripod G s u p) : ℕ :=
  T.toU.length

omit [Fintype V] in
theorem exists_minimal_tripod (G : SimpleGraph V) (hG : G.Connected) (s u p : V) :
    ∃ T : Tripod G s u p, ∀ Q : Tripod G s u p, TripodLength T ≤ TripodLength Q := by
  have hex : ∃ n, ∃ T : Tripod G s u p, TripodLength T = n :=
    ⟨TripodLength (exists_tripod G hG s u p).some,
      (exists_tripod G hG s u p).some, rfl⟩
  let n := Nat.find hex
  obtain ⟨T, hT⟩ := Nat.find_spec hex
  refine ⟨T, fun Q ↦ ?_⟩
  rw [hT]
  exact Nat.find_min' hex ⟨Q, rfl⟩

structure TripodBridge {G : SimpleGraph V} {s u p : V} (T : Tripod G s u p) where
  left : V
  right : V
  walk : G.Walk left right
  path : walk.IsPath
  left_mem : left ∈ T.toU.support
  left_ne : left ≠ T.center
  right_mem : right ∈ T.toS.support ∨ right ∈ T.toP.support
  avoid : T.center ∉ walk.support

omit [Fintype V] [DecidableEq V] in
def Tripod.swapEnds {G : SimpleGraph V} {s u p : V}
    (T : Tripod G s u p) : Tripod G p u s where
  center := T.center
  toS := T.toP
  toU := T.toU
  toP := T.toS
  pathS := T.pathP
  pathU := T.pathU
  pathP := T.pathS
  meetSU := fun v hvP hvU ↦ T.meetUP v hvU hvP
  meetSP := fun v hvP hvS ↦ T.meetSP v hvS hvP
  meetUP := fun v hvU hvS ↦ T.meetSU v hvS hvU

private def BridgeLength {G : SimpleGraph V} {s u p : V} {T : Tripod G s u p}
    (B : TripodBridge T) : ℕ := B.walk.length

omit [Fintype V] [DecidableEq V] in
private theorem exists_minimal_bridge {G : SimpleGraph V} {s u p : V}
    (T : Tripod G s u p) {R : G.Walk u s} (hR : R.IsPath)
    (havoid : T.center ∉ R.support) :
    ∃ B : TripodBridge T, ∀ Q : TripodBridge T, BridgeLength B ≤ BridgeLength Q := by
  have hune : u ≠ T.center := by
    intro h
    apply havoid
    exact h ▸ R.start_mem_support
  let B₀ : TripodBridge T :=
    ⟨u, s, R, hR, T.toU.end_mem_support, hune, Or.inl T.toS.end_mem_support, havoid⟩
  have hex : ∃ n, ∃ B : TripodBridge T, BridgeLength B = n :=
    ⟨BridgeLength B₀, B₀, rfl⟩
  obtain ⟨B, hB⟩ := Nat.find_spec hex
  refine ⟨B, fun Q ↦ ?_⟩
  rw [hB]
  exact Nat.find_min' hex ⟨Q, rfl⟩

omit [Fintype V] in
private theorem minimal_bridge_meet_left {G : SimpleGraph V} {s u p : V}
    {T : Tripod G s u p} (B : TripodBridge T)
    (hmin : ∀ Q : TripodBridge T, BridgeLength B ≤ BridgeLength Q)
    {v : V} (hvB : v ∈ B.walk.support) (hvU : v ∈ T.toU.support) :
    v = B.left := by
  by_contra hv
  let Qwalk := B.walk.dropUntil v hvB
  have hvz : v ≠ T.center := by
    intro h
    exact B.avoid (h ▸ hvB)
  have hQavoid : T.center ∉ Qwalk.support := by
    intro hz
    exact B.avoid (B.walk.support_dropUntil_subset hvB hz)
  let Q : TripodBridge T :=
    ⟨v, B.right, Qwalk, B.path.dropUntil hvB, hvU, hvz, B.right_mem, hQavoid⟩
  have hlen := congrArg Walk.length (B.walk.take_spec hvB)
  simp only [Walk.length_append] at hlen
  have hpos : 0 < (B.walk.takeUntil v hvB).length := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hv (Walk.eq_of_length_eq_zero hz).symm
  have := hmin Q
  dsimp only [Q, BridgeLength, Qwalk] at this
  omega

omit [Fintype V] in
private theorem minimal_bridge_meet_right {G : SimpleGraph V} {s u p : V}
    {T : Tripod G s u p} (B : TripodBridge T)
    (hmin : ∀ Q : TripodBridge T, BridgeLength B ≤ BridgeLength Q)
    {v : V} (hvB : v ∈ B.walk.support)
    (hvR : v ∈ T.toS.support ∨ v ∈ T.toP.support) :
    v = B.right := by
  by_contra hv
  let Qwalk := B.walk.takeUntil v hvB
  have hQavoid : T.center ∉ Qwalk.support := by
    intro hz
    exact B.avoid (B.walk.support_takeUntil_subset hvB hz)
  let Q : TripodBridge T :=
    ⟨B.left, v, Qwalk, B.path.takeUntil hvB, B.left_mem, B.left_ne, hvR, hQavoid⟩
  have hlt : Qwalk.length < B.walk.length := B.walk.length_takeUntil_lt hvB hv
  have := hmin Q
  dsimp only [Q, BridgeLength] at this
  change B.walk.length ≤ Qwalk.length at this
  omega

omit [Fintype V] in
private theorem shorter_tripod_of_bridge_toS {G : SimpleGraph V} {s u p : V}
    (T : Tripod G s u p) (B : TripodBridge T)
    (hmin : ∀ Q : TripodBridge T, BridgeLength B ≤ BridgeLength Q)
    (hBR : B.right ∈ T.toS.support) :
    ∃ Q : Tripod G s u p, Q.toU.length < T.toU.length := by
  let U' := T.toU.dropUntil B.left B.left_mem
  let S' := B.walk.append (T.toS.dropUntil B.right hBR)
  let P' := (T.toU.takeUntil B.left B.left_mem).reverse.append T.toP
  have hBU : ∀ v ∈ B.walk.support, v ∈ T.toU.support → v = B.left :=
    fun _ hvB hvU ↦ minimal_bridge_meet_left B hmin hvB hvU
  have hBST : ∀ v ∈ B.walk.support,
      (v ∈ T.toS.support ∨ v ∈ T.toP.support) → v = B.right :=
    fun _ hvB hvR ↦ minimal_bridge_meet_right B hmin hvB hvR
  have hSne : B.right ≠ T.center := by
    intro h
    exact B.avoid (h ▸ B.walk.end_mem_support)
  have hUcenter : T.center ∉ U'.support := by
    exact path_start_not_mem_drop T.pathU B.left_mem B.left_ne.symm
  have hScenter : T.center ∉ (T.toS.dropUntil B.right hBR).support := by
    exact path_start_not_mem_drop T.pathS hBR hSne.symm
  have hSpath : S'.IsPath := by
    apply isPath_append B.path (T.pathS.dropUntil hBR)
    intro v hvB hvS
    exact hBST v hvB (Or.inl (T.toS.support_dropUntil_subset hBR hvS))
  have hPpath : P'.IsPath := by
    apply isPath_append (T.pathU.takeUntil B.left_mem).reverse T.pathP
    intro v hvU hvP
    have hvU' : v ∈ T.toU.support := by
      rw [Walk.support_reverse] at hvU
      have hvU₀ : v ∈ (T.toU.takeUntil B.left B.left_mem).support := by
        simpa using hvU
      exact T.toU.support_takeUntil_subset B.left_mem hvU₀
    exact T.meetUP v hvU' hvP
  have hSU : ∀ v ∈ S'.support, v ∈ U'.support → v = B.left := by
    intro v hvS hvU
    rw [Walk.mem_support_append_iff] at hvS
    rcases hvS with hvB | hvS
    · exact hBU v hvB (T.toU.support_dropUntil_subset B.left_mem hvU)
    · have hvz := T.meetSU v
        (T.toS.support_dropUntil_subset hBR hvS)
        (T.toU.support_dropUntil_subset B.left_mem hvU)
      exact (hUcenter (hvz ▸ hvU)).elim
  have hUP : ∀ v ∈ U'.support, v ∈ P'.support → v = B.left := by
    intro v hvU hvP
    rw [Walk.mem_support_append_iff] at hvP
    rcases hvP with hvPre | hvP
    · rw [Walk.support_reverse] at hvPre
      have hvPre₀ : v ∈ (T.toU.takeUntil B.left B.left_mem).support := by
        simpa using hvPre
      exact path_take_drop_meet T.pathU B.left_mem hvPre₀ hvU
    · have hvz := T.meetUP v
        (T.toU.support_dropUntil_subset B.left_mem hvU) hvP
      exact (hUcenter (hvz ▸ hvU)).elim
  have hSP : ∀ v ∈ S'.support, v ∈ P'.support → v = B.left := by
    intro v hvS hvP
    rw [Walk.mem_support_append_iff] at hvS hvP
    rcases hvS with hvB | hvS <;> rcases hvP with hvPre | hvP
    · rw [Walk.support_reverse] at hvPre
      have hvPre₀ : v ∈ (T.toU.takeUntil B.left B.left_mem).support := by
        simpa using hvPre
      exact hBU v hvB (T.toU.support_takeUntil_subset B.left_mem hvPre₀)
    · have hvR := hBST v hvB (Or.inr hvP)
      have hz := T.meetSP B.right hBR (hvR ▸ hvP)
      exact (hSne hz).elim
    · rw [Walk.support_reverse] at hvPre
      have hvPre₀ : v ∈ (T.toU.takeUntil B.left B.left_mem).support := by
        simpa using hvPre
      have hz := T.meetSU v
        (T.toS.support_dropUntil_subset hBR hvS)
        (T.toU.support_takeUntil_subset B.left_mem hvPre₀)
      exact (hScenter (hz ▸ hvS)).elim
    · have hz := T.meetSP v (T.toS.support_dropUntil_subset hBR hvS) hvP
      exact (hScenter (hz ▸ hvS)).elim
  let Q : Tripod G s u p :=
    ⟨B.left, S', U', P', hSpath, T.pathU.dropUntil B.left_mem, hPpath, hSU, hSP, hUP⟩
  refine ⟨Q, ?_⟩
  have hlen := congrArg Walk.length (T.toU.take_spec B.left_mem)
  simp only [Walk.length_append] at hlen
  have hpos : 0 < (T.toU.takeUntil B.left B.left_mem).length := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact B.left_ne (Walk.eq_of_length_eq_zero hz).symm
  change (T.toU.dropUntil B.left B.left_mem).length < T.toU.length
  omega

omit [Fintype V] in
theorem shorter_tripod_of_avoiding_path {G : SimpleGraph V} {s u p : V}
    (T : Tripod G s u p) {R : G.Walk u s} (hR : R.IsPath)
    (havoid : T.center ∉ R.support) :
    ∃ Q : Tripod G s u p, Q.toU.length < T.toU.length := by
  obtain ⟨B, hmin⟩ := exists_minimal_bridge T hR havoid
  rcases B.right_mem with hS | hP
  · exact shorter_tripod_of_bridge_toS T B hmin hS
  · let T' := T.swapEnds
    let B' : TripodBridge T' :=
      ⟨B.left, B.right, B.walk, B.path, B.left_mem, B.left_ne, Or.inl hP, B.avoid⟩
    have hmin' : ∀ Q : TripodBridge T', BridgeLength B' ≤ BridgeLength Q := by
      intro Q
      let Q' : TripodBridge T :=
        ⟨Q.left, Q.right, Q.walk, Q.path, Q.left_mem, Q.left_ne,
          Q.right_mem.elim Or.inr Or.inl, Q.avoid⟩
      exact hmin Q'
    obtain ⟨Q, hQ⟩ := shorter_tripod_of_bridge_toS T' B' hmin' hP
    exact ⟨Q.swapEnds, hQ⟩

omit [Fintype V] [DecidableEq V] in
private theorem path_of_away_reachable {G : SimpleGraph V} {z a b : V}
    (haz : a ≠ z) (hbz : b ≠ z)
    (hr : (CycleMidpoint.awayGraph G.Adj G.symm G.loopless {z}).Reachable
      ⟨a, by simpa using haz⟩ ⟨b, by simpa using hbz⟩) :
    ∃ R : G.Walk a b, R.IsPath ∧ z ∉ R.support := by
  let H := CycleMidpoint.awayGraph G.Adj G.symm G.loopless {z}
  let φ : H →g G := ⟨Subtype.val, fun h ↦ h⟩
  apply hr.elim_path
  intro P
  let R₀ := (P : H.Walk ⟨a, by simpa using haz⟩ ⟨b, by simpa using hbz⟩).map φ
  let R : G.Walk a b := R₀.copy rfl rfl
  refine ⟨R, ?_, ?_⟩
  · simpa only [R, Walk.isPath_copy] using
      Walk.map_isPath_of_injective (f := φ) Subtype.val_injective P.isPath
  · intro hz
    change z ∈ R₀.support at hz
    dsimp only [R₀] at hz
    rw [Walk.support_map] at hz
    obtain ⟨v, hv, hvz⟩ := List.mem_map.mp hz
    exact v.property (by simpa using hvz)

theorem graph_route_or_cut (G : SimpleGraph V) (hG : G.Connected)
    {s u p : V} :
    (∃ l : List V, l.Nodup ∧ l.Chain' G.Adj ∧ l.head? = some s ∧
      l.getLast? = some p ∧ u ∈ l) ∨
      ∃ z : V, ∃ C : Finset V, u ∈ C ∧ z ∉ C ∧ s ∉ C ∧ p ∉ C ∧
        ∀ v ∈ C, ∀ w, G.Adj v w → w ∈ C ∨ w = z := by
  obtain ⟨T, hmin⟩ := exists_minimal_tripod G hG s u p
  by_cases hcu : T.center = u
  · let W := T.toS.reverse.append T.toP
    have hW : W.IsPath := by
      apply isPath_append T.pathS.reverse T.pathP
      intro v hvS hvP
      rw [Walk.support_reverse] at hvS
      have hvS' : v ∈ T.toS.support := by simpa using hvS
      exact T.meetSP v hvS' hvP
    left
    refine ⟨W.support, hW.support_nodup, W.chain'_adj_support, ?_, ?_, ?_⟩
    · rw [Walk.support_eq_cons W]
      rfl
    · rw [List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil W), W.getLast_support]
    · rw [← hcu]
      exact Walk.subset_support_append_right T.toS.reverse T.toP T.toP.start_mem_support
  · let D := CycleMidpoint.awayGraph G.Adj G.symm G.loopless {T.center}
    have huz : u ≠ T.center := Ne.symm hcu
    have notReachS (hsz : s ≠ T.center) :
        ¬D.Reachable ⟨u, by simpa using huz⟩ ⟨s, by simpa using hsz⟩ := by
      intro hr
      obtain ⟨R, hR, hRz⟩ := path_of_away_reachable huz hsz hr
      obtain ⟨Q, hQ⟩ := shorter_tripod_of_avoiding_path T hR hRz
      have hle := hmin Q
      exact (Nat.not_lt_of_ge hle hQ)
    have notReachP (hpz : p ≠ T.center) :
        ¬D.Reachable ⟨u, by simpa using huz⟩ ⟨p, by simpa using hpz⟩ := by
      intro hr
      obtain ⟨R, hR, hRz⟩ := path_of_away_reachable huz hpz hr
      obtain ⟨Q, hQ⟩ := shorter_tripod_of_avoiding_path T.swapEnds hR hRz
      have hle := hmin Q.swapEnds
      exact (Nat.not_lt_of_ge hle hQ)
    let C : Finset V := univ.filter fun v ↦
      ∃ hv : v ≠ T.center,
        D.Reachable ⟨u, by simpa using huz⟩ ⟨v, by simpa using hv⟩
    right
    refine ⟨T.center, C, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [C, mem_filter, mem_univ, true_and]
      exact ⟨huz, .rfl⟩
    · simp [C]
    · simp only [C, mem_filter, mem_univ, true_and]
      rintro ⟨hsz, hrs⟩
      exact notReachS hsz hrs
    · simp only [C, mem_filter, mem_univ, true_and]
      rintro ⟨hpz, hrp⟩
      exact notReachP hpz hrp
    · intro v hv w hvw
      by_cases hwz : w = T.center
      · exact Or.inr hwz
      left
      simp only [C, mem_filter, mem_univ, true_and] at hv ⊢
      obtain ⟨hvz, hrv⟩ := hv
      refine ⟨hwz, hrv.trans ?_⟩
      exact (show D.Adj ⟨v, by simpa using hvz⟩ ⟨w, by simpa using hwz⟩ from hvw).reachable

end
end RailBridge.Paired
