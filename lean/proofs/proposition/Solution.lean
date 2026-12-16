import Target
import Mathlib.Algebra.Order.Chebyshev

open Set

def GKWLayer.head {k r : ℕ} (v : GKWPoint 2 (k + r)) : GKWPoint 2 k :=
  fun i => v (i.castAdd r)

def GKWLayer.tail {k r : ℕ} (v : GKWPoint 2 (k + r)) : GKWPoint 2 r :=
  fun i => v (i.natAdd k)

def GKWLayer.horizontal {k r : ℕ} (C : Set (GKWPoint 2 k)) (t : GKWPoint 2 r) :
    Set (GKWPoint 2 (k + r)) :=
  {v | head v ∈ C ∧ tail v = t}

def GKWLayer.vertical {k r : ℕ} (b : GKWPoint 2 k) : Set (GKWPoint 2 (k + r)) :=
  {v | head v = b}

def GKWLayer.singletons {k : ℕ} (P : Set (Set (GKWPoint 2 k))) : Set (GKWPoint 2 k) :=
  {b | {b} ∈ P}

def GKWLayer.glued {k r : ℕ} (P : GKWPoint 2 r → Set (Set (GKWPoint 2 k)))
    (S : Set (GKWPoint 2 k)) : Set (Set (GKWPoint 2 (k + r))) :=
  {U | (∃ t C, C ∈ P t ∧ (∀ b, C ≠ {b}) ∧ U = horizontal C t) ∨
    (∃ b ∈ S, U = vertical b)}

def GKWLayer.restrict {k r : ℕ} (Q : Set (Set (GKWPoint 2 (k + r))))
    (t : GKWPoint 2 r) : Set (Set (GKWPoint 2 k)) :=
  {C | C.Nonempty ∧ ∃ U ∈ Q, C = {b | Fin.append b t ∈ U}}

theorem GKWLayer.head_append {k r : ℕ} (b : GKWPoint 2 k) (t : GKWPoint 2 r) :
    head (Fin.append b t) = b := by
  funext i
  exact Fin.append_left _ _ _

theorem GKWLayer.tail_append {k r : ℕ} (b : GKWPoint 2 k) (t : GKWPoint 2 r) :
    tail (Fin.append b t) = t := by
  funext i
  exact Fin.append_right _ _ _

theorem GKWLayer.cube_nonempty {k s : ℕ} {C : Set (GKWPoint 2 k)}
    (h : gkwCube C s) : C.Nonempty := by
  obtain ⟨F, a, hcard, rfl⟩ := h
  exact ⟨a, fun _ _ => rfl⟩

theorem GKWLayer.zero_cube {k : ℕ} {C : Set (GKWPoint 2 k)}
    (h : gkwCube C 0) : ∃ b, C = {b} := by
  obtain ⟨F, a, hcard, rfl⟩ := h
  have hF := Finset.card_eq_zero.mp hcard
  refine ⟨a, ?_⟩
  ext b
  simp [hF, funext_iff]

theorem GKWLayer.horizontal_cube {k r s : ℕ} {C : Set (GKWPoint 2 k)}
    (h : gkwCube C s) (t : GKWPoint 2 r) : gkwCube (horizontal C t) s := by
  classical
  obtain ⟨F, a, hcard, rfl⟩ := h
  let e : Fin k ↪ Fin (k + r) := Fin.castAddEmb r
  refine ⟨F.map e, Fin.append a t, (Finset.card_map e).trans hcard, ?_⟩
  have hleft (i : Fin k) : i.castAdd r ∈ F.map e ↔ i ∈ F := Finset.mem_map' _
  have hright (i : Fin r) : i.natAdd k ∉ F.map e := by
    intro hi
    obtain ⟨j, _, heq⟩ := Finset.mem_map.mp hi
    have hv := congrArg Fin.val heq
    have hj := j.isLt
    simp [e] at hv
    omega
  ext v
  constructor
  · rintro ⟨hv, ht⟩
    change ∀ i, i ∉ F.map e → v i = Fin.append a t i
    refine Fin.addCases (fun i hi => ?_) (fun i _ => ?_)
    · rw [Fin.append_left]
      exact hv i (fun h => hi ((hleft i).mpr h))
    · rw [Fin.append_right]
      exact congrFun ht i
  · intro hv
    refine ⟨fun i hi => ?_, ?_⟩
    · simpa only [head, Fin.append_left] using hv (i.castAdd r) (fun h => hi ((hleft i).mp h))
    · funext i
      simpa only [tail, Fin.append_right] using hv (i.natAdd k) (hright i)

theorem GKWLayer.vertical_cube {k r : ℕ} (b : GKWPoint 2 k) :
    gkwCube (vertical b : Set (GKWPoint 2 (k + r))) r := by
  classical
  let e : Fin r ↪ Fin (k + r) := ⟨Fin.natAdd k, Fin.natAdd_injective r k⟩
  let F : Finset (Fin (k + r)) := Finset.univ.map e
  let t : GKWPoint 2 r := fun _ => 0
  have hleft (i : Fin k) : i.castAdd r ∉ F := by
    intro hi
    obtain ⟨j, _, heq⟩ := Finset.mem_map.mp hi
    have hv := congrArg Fin.val heq
    have hi' := i.isLt
    simp [e] at hv
    omega
  have hright (i : Fin r) : i.natAdd k ∈ F :=
    Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  refine ⟨F, Fin.append b t, by simp [F], ?_⟩
  ext v
  constructor
  · intro hv
    change ∀ i, i ∉ F → v i = Fin.append b t i
    refine Fin.addCases (fun i _ => ?_) (fun i hi => (hi (hright i)).elim)
    rw [Fin.append_left]
    exact congrFun hv i
  · intro hv
    funext i
    simpa only [head, Fin.append_left] using hv (i.castAdd r) (hleft i)

theorem GKWLayer.eq_of_common_point {k : ℕ} {D : Set ℕ} {P : Set (Set (GKWPoint 2 k))}
    (hp : P ∈ gkwPartitions 2 k D Set.univ) {C C' : Set (GKWPoint 2 k)}
    (hc : C ∈ P) (hc' : C' ∈ P) {v : GKWPoint 2 k} (hv : v ∈ C) (hv' : v ∈ C') :
    C = C' := by
  by_contra hne
  exact (Set.disjoint_left.mp (hp.2.1 hc hc' hne)) hv hv'

theorem GKWLayer.glued_mem {k r : ℕ} {D : Set ℕ}
    {P : GKWPoint 2 r → Set (Set (GKWPoint 2 k))} {S : Set (GKWPoint 2 k)}
    (hp : ∀ t, P t ∈ gkwPartitions 2 k (insert 0 D) Set.univ)
    (hs : ∀ t, singletons (P t) = S) :
    glued P S ∈ gkwPartitions 2 (k + r) (insert r D) Set.univ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro U (⟨t, C, hc, hn, rfl⟩ | ⟨b, hb, rfl⟩)
    · obtain ⟨s, hd, hcube⟩ := (hp t).1 C hc
      have hsD : s ∈ D := by
        rcases hd with he | hm
        · subst s
          obtain ⟨b, hb⟩ := zero_cube hcube
          exact (hn b hb).elim
        · exact hm
      exact ⟨s, mem_insert_of_mem _ hsD, horizontal_cube hcube t⟩
    · exact ⟨r, mem_insert _ _, vertical_cube b⟩
  · intro U hu V hv hne
    rw [Set.disjoint_left]
    intro x hx hy
    apply hne
    rcases hu with ⟨t, C, hc, hn, rfl⟩ | ⟨b, hb, rfl⟩
    · rcases hv with ⟨t', C', hc', hn', rfl⟩ | ⟨b', hb', rfl⟩
      · change head x ∈ C ∧ tail x = t at hx
        change head x ∈ C' ∧ tail x = t' at hy
        obtain rfl : t = t' := hx.2.symm.trans hy.2
        rw [eq_of_common_point (hp t) hc hc' hx.1 hy.1]
      · change head x ∈ C ∧ tail x = t at hx
        change head x = b' at hy
        have hsing : {b'} ∈ P t := by
          change b' ∈ singletons (P t)
          rw [hs t]
          exact hb'
        exact (hn b' (eq_of_common_point (hp t) hc hsing hx.1 (by simpa))).elim
    · rcases hv with ⟨t, C, hc, hn, rfl⟩ | ⟨b', hb', rfl⟩
      · change head x ∈ C ∧ tail x = t at hy
        change head x = b at hx
        have hsing : {b} ∈ P t := by
          change b ∈ singletons (P t)
          rw [hs t]
          exact hb
        exact (hn b (eq_of_common_point (hp t) hc hsing hy.1 (by simpa))).elim
      · change head x = b at hx
        change head x = b' at hy
        rw [hx.symm.trans hy]
  · ext x
    refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
    have hcov : head x ∈ ⋃₀ P (tail x) := by rw [(hp (tail x)).2.2]; exact mem_univ _
    obtain ⟨C, hc, hx⟩ := mem_sUnion.mp hcov
    by_cases hn : ∃ b, C = {b}
    · obtain ⟨b, rfl⟩ := hn
      refine mem_sUnion.mpr ⟨vertical (r := r) b, Or.inr ⟨b, ?_, rfl⟩, hx⟩
      rw [← hs (tail x)]
      exact hc
    · exact mem_sUnion.mpr ⟨horizontal C (tail x),
        Or.inl ⟨tail x, C, hc, fun b he => hn ⟨b, he⟩, rfl⟩, hx, rfl⟩

theorem GKWLayer.restrict_glued {k r : ℕ} {D : Set ℕ}
    {P : GKWPoint 2 r → Set (Set (GKWPoint 2 k))} {S : Set (GKWPoint 2 k)}
    (hp : ∀ t, P t ∈ gkwPartitions 2 k (insert 0 D) Set.univ)
    (hs : ∀ t, singletons (P t) = S) (t : GKWPoint 2 r) :
    restrict (glued P S) t = P t := by
  ext C
  constructor
  · rintro ⟨hne, U, hU, rfl⟩
    rcases hU with ⟨t', B, hb, _, rfl⟩ | ⟨b, hb, rfl⟩
    · obtain ⟨v, hv⟩ := hne
      change head (Fin.append v t) ∈ B ∧ tail (Fin.append v t) = t' at hv
      have he : t = t' := (tail_append v t).symm.trans hv.2
      subst t'
      have hres : {v | Fin.append v t ∈ horizontal B t} = B := by
        ext v
        simp [horizontal, head_append, tail_append]
      rwa [hres]
    · have hres : {v | Fin.append v t ∈ vertical (r := r) b} = {b} := by
        ext v
        simp [vertical, head_append]
      rw [hres]
      change b ∈ singletons (P t)
      rwa [hs t]
  · intro hc
    obtain ⟨s, _, hcub⟩ := (hp t).1 C hc
    refine ⟨cube_nonempty hcub, ?_⟩
    by_cases hn : ∃ b, C = {b}
    · obtain ⟨b, rfl⟩ := hn
      refine ⟨vertical (r := r) b, Or.inr ⟨b, ?_, rfl⟩, ?_⟩
      · rw [← hs t]
        exact hc
      · ext v
        simp [vertical, head_append]
    · refine ⟨horizontal C t, Or.inl ⟨t, C, hc, fun b h => hn ⟨b, h⟩, rfl⟩, ?_⟩
      ext v
      simp [horizontal, head_append, tail_append]


open Set Finset
open scoped BigOperators

def GKWLayer.fiber {k : ℕ} (A : Set (Set (Set (GKWPoint 2 k)))) (S : Set (GKWPoint 2 k)) :
    Set (Set (Set (GKWPoint 2 k))) :=
  {P ∈ A | singletons P = S}

theorem GKWLayer.sum_fiber_ncard {k : ℕ} (A : Set (Set (Set (GKWPoint 2 k)))) :
    (∑ S : Set (GKWPoint 2 k), (fiber A S).ncard) = A.ncard := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Set.toFinite A).toFinset) (t := Finset.univ)
    (f := GKWLayer.singletons) (fun _ _ => Finset.mem_univ _)
  rw [← Set.ncard_eq_toFinset_card] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro S _
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext P
  simp [GKWLayer.fiber]

theorem GKWLayer.holder {k : ℕ} (A : Set (Set (Set (GKWPoint 2 k))))
    {m : ℕ} (hm : 0 < m) :
    let a := fun S : Set (GKWPoint 2 k) => ((fiber A S).ncard : ℝ)
    let K := ({S | 0 < a S}.ncard : ℝ)
    (A.ncard : ℝ) ^ m / K ^ (m - 1) ≤ ∑ S : Set (GKWPoint 2 k), a S ^ m := by
  classical
  dsimp only
  let a := fun S : Set (GKWPoint 2 k) => ((fiber A S).ncard : ℝ)
  let K : Set (Set (GKWPoint 2 k)) := {S | 0 < a S}
  let T := (Set.toFinite K).toFinset
  have hnonneg (S : Set (GKWPoint 2 k)) : 0 ≤ a S := Nat.cast_nonneg _
  have hzero (S : Set (GKWPoint 2 k)) (hx : S ∉ T) : a S = 0 := by
    apply le_antisymm _ (hnonneg S)
    apply le_of_not_gt
    simpa [T, K] using hx
  have htotal : (∑ S ∈ T, a S) = A.ncard := by
    calc
      (∑ S ∈ T, a S) = ∑ S : Set (GKWPoint 2 k), a S := by
        exact Finset.sum_subset (Finset.subset_univ _) (fun S _ hS => hzero S hS)
      _ = A.ncard := by
        dsimp [a]
        exact_mod_cast sum_fiber_ncard A
  have hK : T.card = K.ncard := (Set.ncard_eq_toFinset_card _).symm
  have hm' : m - 1 + 1 = m := by omega
  have h := pow_sum_div_card_le_sum_pow (s := T) (f := a) (fun S _ => hnonneg S) (m - 1)
  rw [hm', htotal, hK] at h
  calc
    _ ≤ ∑ S ∈ T, a S ^ m := h
    _ ≤ ∑ S : Set (GKWPoint 2 k), a S ^ m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun S _ _ => pow_nonneg (hnonneg S) _)

theorem GKWLayer.count_glued {k r : ℕ} {D : Set ℕ}
    {A : Set (Set (Set (GKWPoint 2 k)))}
    (hA : A ⊆ gkwPartitions 2 k (insert 0 D) Set.univ) :
    (∑ S : Set (GKWPoint 2 k), ((fiber A S).ncard : ℝ) ^ (2^r : ℕ)) ≤
      gkwF 2 (k+r) (insert r D) := by
  classical
  let Input := Σ S : Set (GKWPoint 2 k), GKWPoint 2 r → fiber A S
  let f : Input → gkwPartitions 2 (k+r) (insert r D) Set.univ := fun I =>
    ⟨glued (fun t => I.2 t) I.1,
     glued_mem (fun t => hA (I.2 t).property.1) (fun t => (I.2 t).property.2)⟩
  have hinj : Function.Injective f := by
    rintro ⟨S, P⟩ ⟨S', P'⟩ h
    have hglue := congrArg Subtype.val h
    change glued (fun t => P t) S = glued (fun t => P' t) S' at hglue
    have hrecover (t : GKWPoint 2 r) : (P t : Set (Set (GKWPoint 2 k))) = P' t := by
      have hP := restrict_glued (fun t => hA (P t).property.1)
        (fun t => (P t).property.2) t
      have hP' := restrict_glued (fun t => hA (P' t).property.1)
        (fun t => (P' t).property.2) t
      rw [← hP, ← hP', hglue]
    have hS : S = S' := by
      let t : GKWPoint 2 r := fun _ => 0
      rw [← (P t).property.2, hrecover, (P' t).property.2]
    subst S'
    congr
    funext t
    exact Subtype.ext (hrecover t)
  have hle := Nat.card_le_card_of_injective f hinj
  have hinput : Nat.card Input = ∑ S : Set (GKWPoint 2 k), (fiber A S).ncard ^ (2^r : ℕ) := by
    dsimp [Input]
    rw [Nat.card_sigma]
    apply Finset.sum_congr rfl
    intro S _
    rw [Nat.card_fun, Nat.card_coe_set_eq, Nat.card_fun, Nat.card_fin, Nat.card_fin]
  rw [hinput, Nat.card_coe_set_eq] at hle
  unfold gkwF
  exact_mod_cast hle

theorem wishpool_solution : wishpool_target_prop := by
  intro k r hk hr D hD A hNonempty hA
  dsimp only
  change _ ≤ gkwF 2 (k+r) (insert r D) ∧ _ ≤ _
  exact ⟨GKWLayer.count_glued hA, GKWLayer.holder A (by positivity)⟩
