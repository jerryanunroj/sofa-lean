import SofaProof.Paper.Ch19_L1922

/-!
# Lemma 19.2.2, second sentence: the half-plane description of `R_B` and `R_D`

Lemma 19.2.2 states: `R_B = H_α(φ)° ∩ {p₂ > 0} ∖ B♯` with
`B♯ = ⋂_{ψ ∈ [α(φ)+π, 3π/2]} H_B(ψ)`, and the mirror statement for `R_D`.

In `Ch19_L1922.lean` the tail region is the tangent cap `R_B = conv({X_α(φ)} ∪ B) ∖ B`
(`L1922.regionB`). Here we compare it with the paper's description
`regionBH = H_α(φ)° ∩ {p₂ > 0} ∖ B♯`, where
* `H_α(φ)° = {z : A_z(φ) > 0}` is the open side of the cut line `Π_α` that contains `B`
  (`A_z(t) = (z − q(t)) · u_α(t)`, `wallAz`);
* `H_B(ψ) = {z : z · u_ψ ≤ h_B(ψ)}`, and `B♯ = ⋂_{ψ ∈ [α(φ)+π, 3π/2]} H_B(ψ)` (`sharpB`).

**What is proved** (`lem1922H_B`, `lem1922H_D`), for every triple `(K, B, D) ∈ L_θ(φ, χ)` with
`π/2 < θ < π` and `0 < φ < χ < θ`:
1. `B ⊆ B♯`;
2. exact equality on the open wedge: `conv({X_α(φ)} ∪ B) ∖ B ∩ (H_α(φ)° ∩ {p₂ > 0}) = R_B^{paper}`,
   so in particular `R_B^{paper} ⊆ R_B`;
3. the difference `R_B ∖ R_B^{paper}` lies on the two boundary lines of the wedge, the cut line
   `Π_α` and the floor `{p₂ = 0}`;
4. hence `R_B = R_B^{paper}` up to a null set, and `|R_B| = |R_B^{paper}|`.
The same holds for `R_D` with `H_β(χ)° = {B_z(χ) > 0}` and
`D♯ = ⋂_{ψ ∈ [3π/2, β(χ)+π]} H_D(ψ)`.

The statement is an equality up to a null set, not an exact equality: the two sets can differ by
points of the segments `[Y_B, X_α(φ)]` and `[X_α(φ), Y'_B]`, which belong to
`conv({X_α(φ)} ∪ B) ∖ B` but not to the open wedge.

The geometry is done once, for a compact convex `B` and a point `X` on the support lines
of normals `a < b < a + π` (`Core`):
* `B + C ⊆ B♯`, with `C` the cone `{c : c · u_a ≤ 0, c · u_b ≤ 0}`;
* `conv({X} ∪ B) ∩ B♯ = B` (if `X · u_ψ > h_B(ψ)` then `ψ ∈ (a, b)` mod `2π`);
* every point of the closed wedge lies on a ray from `X` through a point of `B`
  (when `X ∉ B`), so a wedge point outside `conv({X} ∪ B)` lies in `B + C ⊆ B♯`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.L1922H

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open AngledSofa.Obtuse.PatternI.L1922
open scoped RealInnerProductSpace ENNReal

/-! ## The core geometry -/

section Core

/-- `B♯ = ⋂_{ψ ∈ [a, b]} H_B(ψ)`. -/
def sharp (B : Set ℝ²) (a b : ℝ) : Set ℝ² :=
  ⋂ ψ ∈ Icc a b, {z | ⟪z, u ψ⟫ ≤ supportFn B ψ}

/-- The open wedge `{z · u_a < h_B(a), z · u_b < h_B(b)}`. -/
def wedgeO (B : Set ℝ²) (a b : ℝ) : Set ℝ² :=
  {z | ⟪z, u a⟫ < supportFn B a ∧ ⟪z, u b⟫ < supportFn B b}

theorem inner_comb (p : ℝ²) (a b ψ : ℝ) :
    sin (b - a) * ⟪p, u ψ⟫ = sin (b - ψ) * ⟪p, u a⟫ + sin (ψ - a) * ⟪p, u b⟫ := by
  simp only [inner_eq, u_coord_zero, u_coord_one, sin_sub]; ring

theorem convex_inner_le (v : ℝ²) (c : ℝ) : Convex ℝ {z : ℝ² | ⟪z, v⟫ ≤ c} := by
  intro x hx y hy s t hs ht hst
  simp only [mem_setOf_eq, inner_add_left, real_inner_smul_left] at hx hy ⊢
  have e : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]

/-- A line `{z · v = c}`, `v ≠ 0`, is a null set. -/
theorem volume_line {v : ℝ²} (hv : v ≠ 0) (c : ℝ) : volume {z : ℝ² | ⟪z, v⟫ = c} = 0 := by
  set L := {z : ℝ² | ⟪z, v⟫ = c} with hL
  have hconv : Convex ℝ L := by
    intro x hx y hy s t hs ht hst
    simp only [hL, mem_setOf_eq, inner_add_left, real_inner_smul_left] at hx hy ⊢
    rw [hx, hy]; linear_combination c * hst
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hint : ¬ (interior L).Nonempty := by
    rintro ⟨z, hz⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
    have hmem : z + (ε / 2 / ‖v‖) • v ∈ interior L := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), div_mul_cancel₀ _ hnv.ne']
      linarith)
    have h1 : ⟪z + (ε / 2 / ‖v‖) • v, v⟫ = c := by
      have := interior_subset hmem; simpa [hL] using this
    have h0 : ⟪z, v⟫ = c := by
      have := interior_subset hz; simpa [hL] using this
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h0] at h1
    have : ε / 2 / ‖v‖ * ‖v‖ ^ 2 = 0 := by linarith
    have hp : 0 < ε / 2 / ‖v‖ * ‖v‖ ^ 2 := by positivity
    linarith
  have hspan : affineSpan ℝ L ≠ ⊤ := fun hh =>
    hint (hconv.interior_nonempty_iff_affineSpan_eq_top.2 hh)
  exact measure_mono_null (subset_affineSpan ℝ L) (Measure.addHaar_affineSubspace volume _ hspan)

theorem u_ne_zero (t : ℝ) : u t ≠ 0 := by
  intro h; have := norm_u t; rw [h, norm_zero] at this; exact zero_ne_one this

variable {B : Set ℝ²} {a b : ℝ} {X : ℝ²}
  (hB : IsCompact B) (hconv : Convex ℝ B) (hne : B.Nonempty)
  (hab0 : 0 < b - a) (hab1 : b - a < π)
  (hXa : ⟪X, u a⟫ = supportFn B a) (hXb : ⟪X, u b⟫ = supportFn B b)

include hab0 hab1 in
theorem sin_nonneg_of_mem {ψ : ℝ} (hψ : ψ ∈ Icc a b) : 0 ≤ sin (b - ψ) ∧ 0 ≤ sin (ψ - a) :=
  ⟨sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ.2]) (by linarith [hψ.1]),
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ.1]) (by linarith [hψ.2])⟩

include hB hab0 hab1 in
/-- `B + C ⊆ B♯`, `C = {c · u_a ≤ 0, c · u_b ≤ 0}`. -/
theorem add_cone_mem_sharp {y c : ℝ²} (hy : y ∈ B) (hca : ⟪c, u a⟫ ≤ 0) (hcb : ⟪c, u b⟫ ≤ 0) :
    y + c ∈ sharp B a b := by
  simp only [sharp, mem_iInter₂, mem_setOf_eq]
  intro ψ hψ
  obtain ⟨s1, s2⟩ := sin_nonneg_of_mem hab0 hab1 hψ
  have hs : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi hab0 hab1
  have hc := inner_comb c a b ψ
  have h1 := mul_nonpos_of_nonneg_of_nonpos s1 hca
  have h2 := mul_nonpos_of_nonneg_of_nonpos s2 hcb
  have hcψ : ⟪c, u ψ⟫ ≤ 0 := by
    by_contra h
    push_neg at h
    have := mul_pos hs h
    linarith
  rw [inner_add_left]
  linarith [le_supportFn hB hy ψ]

include hB hab0 hab1 in
/-- `B ⊆ B♯`. -/
theorem subset_sharp : B ⊆ sharp B a b := fun y hy => by
  simpa using add_cone_mem_sharp hB hab0 hab1 hy (c := 0) (by simp) (by simp)

include hB hXa hXb in
/-- `conv({X} ∪ B)` lies in the closed wedge. -/
theorem hull_sub_wedge {z : ℝ²} (hz : z ∈ convexHull ℝ (insert X B)) :
    ⟪z, u a⟫ ≤ supportFn B a ∧ ⟪z, u b⟫ ≤ supportFn B b := by
  have hsub : convexHull ℝ (insert X B) ⊆
      {z | ⟪z, u a⟫ ≤ supportFn B a} ∩ {z | ⟪z, u b⟫ ≤ supportFn B b} := by
    refine convexHull_min ?_ ((convex_inner_le _ _).inter (convex_inner_le _ _))
    intro p hp
    rcases hp with rfl | hp
    · exact ⟨hXa.le, hXb.le⟩
    · exact ⟨le_supportFn hB hp a, le_supportFn hB hp b⟩
  exact hsub hz

include hB hne hab0 hab1 hXa hXb in
/-- If `X · u_ψ > h_B(ψ)`, then `sin(ψ − a) > 0` and `sin(b − ψ) > 0`. -/
theorem key {ψ : ℝ} (hψ : supportFn B ψ < ⟪X, u ψ⟫) : 0 < sin (ψ - a) ∧ 0 < sin (b - ψ) := by
  have hs : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi hab0 hab1
  set P := vtxP B a
  set M := vtxM B b
  have hP := vtxP_mem hB hne a
  have hM := vtxM_mem hB hne b
  have hPa : ⟪P, u a⟫ = supportFn B a := inner_vtxP_u B a
  have hMb : ⟪M, u b⟫ = supportFn B b := inner_vtxM_u B b
  have cM := inner_comb (X - M) a b ψ
  have cP := inner_comb (X - P) a b ψ
  simp only [inner_sub_left] at cM cP
  have m1 := le_supportFn hB hM ψ
  have m2 := le_supportFn hB hM a
  have p1 := le_supportFn hB hP ψ
  have p2 := le_supportFn hB hP b
  constructor
  · by_contra h
    push_neg at h
    have : sin (ψ - a) * (⟪X, u b⟫ - ⟪P, u b⟫) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (by linarith)
    have : 0 < sin (b - a) * (⟪X, u ψ⟫ - ⟪P, u ψ⟫) := mul_pos hs (by linarith)
    rw [hXa, hPa, sub_self, mul_zero, zero_add] at cP
    linarith
  · by_contra h
    push_neg at h
    have : sin (b - ψ) * (⟪X, u a⟫ - ⟪M, u a⟫) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (by linarith)
    have : 0 < sin (b - a) * (⟪X, u ψ⟫ - ⟪M, u ψ⟫) := mul_pos hs (by linarith)
    rw [hXb, hMb, sub_self, mul_zero, add_zero] at cM
    linarith

include hab0 hab1 in
/-- A direction with `sin(ψ − a) > 0` and `sin(b − ψ) > 0` is `ψ' ∈ [a, b]` mod `2π`. -/
theorem reduce {ψ : ℝ} (h1 : 0 < sin (ψ - a)) (h2 : 0 < sin (b - ψ)) :
    ∃ ψ' ∈ Icc a b, u ψ' = u ψ := by
  have hpi := pi_pos
  set n := ⌊(ψ - a) / (2 * π)⌋
  have f1 : (n : ℝ) ≤ (ψ - a) / (2 * π) := Int.floor_le _
  have f2 : (ψ - a) / (2 * π) < n + 1 := Int.lt_floor_add_one _
  have g1 : (n : ℝ) * (2 * π) ≤ ψ - a := by rwa [le_div_iff₀ (by positivity)] at f1
  have g2 : ψ - a < (n + 1) * (2 * π) := by rwa [div_lt_iff₀ (by positivity)] at f2
  set ψ' := ψ - n * (2 * π)
  have hu : u ψ' = u ψ := by
    simp only [u, ψ', cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  have e1 : sin (ψ' - a) = sin (ψ - a) := by
    rw [show ψ' - a = ψ - a - n * (2 * π) by ring, sin_sub_int_mul_two_pi]
  have e2 : sin (b - ψ') = sin (b - ψ) := by
    rw [show b - ψ' = b - ψ + n * (2 * π) by ring, sin_add_int_mul_two_pi]
  have hlo : a ≤ ψ' := by simp only [ψ']; linarith
  have hhi : ψ' < a + 2 * π := by simp only [ψ']; linarith
  have hlt : ψ' - a < π := by
    by_contra h
    push_neg at h
    have : sin (ψ' - a) ≤ 0 := by
      rw [show ψ' - a = (ψ' - a - π) + π by ring, sin_add_pi]
      have := sin_nonneg_of_nonneg_of_le_pi (x := ψ' - a - π) (by linarith) (by linarith)
      linarith
    linarith
  have hb : ψ' < b := by
    by_contra h
    push_neg at h
    have : sin (b - ψ') ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    linarith
  exact ⟨ψ', ⟨hlo, hb.le⟩, hu⟩

include hB hconv hne hab0 hab1 hXa hXb in
/-- `conv({X} ∪ B) ∩ B♯ = B`. -/
theorem hull_inter_sharp {z : ℝ²} (hz : z ∈ convexHull ℝ (insert X B)) (hzs : z ∈ sharp B a b) :
    z ∈ B := by
  refine mem_of_forall_inner_le_supportFn hB hconv hne fun t => ?_
  by_contra hlt
  push_neg at hlt
  have hmax : ⟪z, u t⟫ ≤ max ⟪X, u t⟫ (supportFn B t) := by
    have hsub : convexHull ℝ (insert X B) ⊆ {p | ⟪p, u t⟫ ≤ max ⟪X, u t⟫ (supportFn B t)} := by
      refine convexHull_min ?_ (convex_inner_le _ _)
      intro p hp
      rcases hp with rfl | hp
      · simp only [mem_setOf_eq]; exact le_max_left _ _
      · simp only [mem_setOf_eq]; exact (le_supportFn hB hp t).trans (le_max_right _ _)
    exact hsub hz
  have hXt : supportFn B t < ⟪X, u t⟫ := by
    by_contra h
    push_neg at h
    rw [max_eq_right h] at hmax
    linarith
  obtain ⟨s1, s2⟩ := key hB hne hab0 hab1 hXa hXb hXt
  obtain ⟨ψ', hψ', hu⟩ := reduce hab0 hab1 s1 s2
  have := (mem_iInter₂.1 hzs) ψ' hψ'
  simp only [mem_setOf_eq] at this
  have hsupp : supportFn B ψ' = supportFn B t := by
    have hp : proj ψ' = proj t := by funext p; simp only [proj, hu]
    simp only [supportFn, hp]
  rw [hu, hsupp] at this
  linarith

include hB hconv hne hab0 hab1 hXa hXb in
/-- A point of the closed wedge outside `B♯` lies in `conv({X} ∪ B)`. -/
theorem mem_hull_of_wedge {z : ℝ²} (hza : ⟪z, u a⟫ ≤ supportFn B a)
    (hzb : ⟪z, u b⟫ ≤ supportFn B b) (hzs : z ∉ sharp B a b) :
    z ∈ convexHull ℝ (insert X B) := by
  have hsab : sin (b - a) ≠ 0 := (sin_pos_of_pos_of_lt_pi hab0 hab1).ne'
  set P := vtxP B a
  set M := vtxM B b
  have hP := vtxP_mem hB hne a
  have hM := vtxM_mem hB hne b
  have hPa : ⟪P, u a⟫ = supportFn B a := inner_vtxP_u B a
  have hMb : ⟪M, u b⟫ = supportFn B b := inner_vtxM_u B b
  have hXmem : X ∈ convexHull ℝ (insert X B) := subset_convexHull ℝ _ (mem_insert _ _)
  -- if `X ∈ B`, the whole closed wedge lies in `B♯`
  have hXB : X ∉ B := by
    intro hX
    apply hzs
    have := add_cone_mem_sharp hB hab0 hab1 hX (c := z - X)
      (by rw [inner_sub_left]; linarith) (by rw [inner_sub_left]; linarith)
    simpa using this
  have hPb : ⟪P - X, u b⟫ < 0 := by
    rw [inner_sub_left]
    rcases (le_supportFn hB hP b).lt_or_eq with h | h
    · linarith
    · exfalso
      exact hXB (by
        rw [show X = P from eq_of_inner_u_eq_two hsab (by rw [hXa, hPa]) (by rw [hXb, h])]
        exact hP)
  have hMa : ⟪M - X, u a⟫ < 0 := by
    rw [inner_sub_left]
    rcases (le_supportFn hB hM a).lt_or_eq with h | h
    · linarith
    · exfalso
      exact hXB (by
        rw [show X = M from eq_of_inner_u_eq_two hsab (by rw [hXa, h]) (by rw [hXb, hMb])]
        exact hM)
  set α := ⟪z - X, u b⟫ / ⟪P - X, u b⟫ with hα
  set β := ⟪z - X, u a⟫ / ⟪M - X, u a⟫ with hβ
  have hα0 : 0 ≤ α := div_nonneg_of_nonpos (by rw [inner_sub_left]; linarith) hPb.le
  have hβ0 : 0 ≤ β := div_nonneg_of_nonpos (by rw [inner_sub_left]; linarith) hMa.le
  have hPXa : ⟪P - X, u a⟫ = 0 := by rw [inner_sub_left, hPa, hXa, sub_self]
  have hMXb : ⟪M - X, u b⟫ = 0 := by rw [inner_sub_left, hMb, hXb, sub_self]
  have hd : z - X = α • (P - X) + β • (M - X) := by
    refine eq_of_inner_u_eq_two hsab ?_ ?_
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hPXa, mul_zero, zero_add,
        hβ, div_mul_cancel₀ _ hMa.ne]
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hMXb, mul_zero, add_zero,
        hα, div_mul_cancel₀ _ hPb.ne]
  have hz : z = X + α • (P - X) + β • (M - X) := by rw [add_assoc, ← hd]; abel
  set s := α + β with hs
  rcases (add_nonneg hα0 hβ0).eq_or_lt with h0 | hpos
  · -- `z = X`
    have hα' : α = 0 := by linarith
    have hβ' : β = 0 := by linarith
    rw [hz, hα', hβ', zero_smul, zero_smul, add_zero, add_zero]
    exact hXmem
  · set y := (α / s) • P + (β / s) • M with hy
    have hyB : y ∈ B := hconv hP hM (div_nonneg hα0 hpos.le) (div_nonneg hβ0 hpos.le)
      (by rw [← add_div]; exact div_self hpos.ne')
    have e1 : s * (α / s) = α := by
      rw [mul_div_assoc', mul_div_right_comm, div_self hpos.ne', one_mul]
    have e2 : s * (β / s) = β := by
      rw [mul_div_assoc', mul_div_right_comm, div_self hpos.ne', one_mul]
    have hzy : z = (1 - s) • X + s • y := by
      rw [hz, hy, smul_add, smul_smul, smul_smul, e1, e2]
      module
    rcases le_or_gt s 1 with hs1 | hs1
    · rw [hzy]
      exact (convex_convexHull ℝ _) hXmem (subset_convexHull ℝ _ (mem_insert_of_mem _ hyB))
        (by linarith) hpos.le (by ring)
    · exfalso
      apply hzs
      have hya := le_supportFn hB hyB a
      have hyb := le_supportFn hB hyB b
      have := add_cone_mem_sharp hB hab0 hab1 hyB (c := (s - 1) • (y - X))
        (by rw [real_inner_smul_left, inner_sub_left]
            exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
        (by rw [real_inner_smul_left, inner_sub_left]
            exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      rw [hzy]
      convert this using 1
      module

include hB hconv hne hab0 hab1 hXa hXb in
/-- **The core comparison**: on the open wedge, `conv({X} ∪ B) ∖ B` is exactly the wedge
minus `B♯`. -/
theorem region_inter_wedge :
    (convexHull ℝ (insert X B) \ B) ∩ wedgeO B a b = wedgeO B a b \ sharp B a b := by
  ext z
  constructor
  · rintro ⟨⟨hz, hzB⟩, hw⟩
    exact ⟨hw, fun hs => hzB (hull_inter_sharp hB hconv hne hab0 hab1 hXa hXb hz hs)⟩
  · rintro ⟨hw, hs⟩
    exact ⟨⟨mem_hull_of_wedge hB hconv hne hab0 hab1 hXa hXb hw.1.le hw.2.le hs,
      fun hzB => hs (subset_sharp hB hab0 hab1 hzB)⟩, hw⟩

include hB hconv hne hab0 hab1 hXa hXb in
/-- The rest of `conv({X} ∪ B) ∖ B` lies on the two edges of the wedge. -/
theorem region_diff_sub :
    (convexHull ℝ (insert X B) \ B) \ (wedgeO B a b \ sharp B a b) ⊆
      {z | ⟪z, u a⟫ = supportFn B a} ∪ {z | ⟪z, u b⟫ = supportFn B b} := by
  rintro z ⟨hz, hnot⟩
  have hw : z ∉ wedgeO B a b := fun hw => hnot (by
    rw [← region_inter_wedge hB hconv hne hab0 hab1 hXa hXb]; exact ⟨hz, hw⟩)
  obtain ⟨ha, hb⟩ := hull_sub_wedge hB hXa hXb hz.1
  simp only [wedgeO, mem_setOf_eq, not_and_or, not_lt] at hw
  rcases hw with h | h
  · exact Or.inl (le_antisymm ha h)
  · exact Or.inr (le_antisymm hb h)

include hB hconv hne hab0 hab1 hXa hXb in
/-- `conv({X} ∪ B) ∖ B` and `wedge ∖ B♯` agree up to a null set. -/
theorem region_ae_eq :
    (convexHull ℝ (insert X B) \ B : Set ℝ²) =ᵐ[volume] (wedgeO B a b \ sharp B a b : Set ℝ²) := by
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · refine measure_mono_null (region_diff_sub hB hconv hne hab0 hab1 hXa hXb) ?_
    exact measure_union_null (volume_line (u_ne_zero a) _) (volume_line (u_ne_zero b) _)
  · rw [← region_inter_wedge hB hconv hne hab0 hab1 hXa hXb, diff_eq_empty.2 inter_subset_left,
      measure_empty]

end Core

/-! ## Lemma 19.2.2: the half-plane description -/

variable {θ φ χ : ℝ} {K B D : Set ℝ²}

/-- The open half-plane `H_α(φ)° = {z : A_z(φ) > 0}`: the open side of the cut line `Π_α`
containing `B`. -/
def halfAlOpen (θ φ : ℝ) (K : Set ℝ²) : Set ℝ² := {z | 0 < wallAz θ K z φ}

/-- The open half-plane `H_β(χ)° = {z : B_z(χ) > 0}`: the open side of the cut line `Π_β`
containing `D`. -/
def halfBeOpen (θ χ : ℝ) (K : Set ℝ²) : Set ℝ² := {z | 0 < wallBz θ K z χ}

/-- `B♯ = ⋂_{ψ ∈ [α(φ)+π, 3π/2]} H_B(ψ)`. -/
def sharpB (θ φ : ℝ) (B : Set ℝ²) : Set ℝ² :=
  ⋂ ψ ∈ Icc (al θ φ + π) (3 * π / 2), {z | ⟪z, u ψ⟫ ≤ supportFn B ψ}

/-- `D♯ = ⋂_{ψ ∈ [3π/2, β(χ)+π]} H_D(ψ)`. -/
def sharpD (χ : ℝ) (D : Set ℝ²) : Set ℝ² :=
  ⋂ ψ ∈ Icc (3 * π / 2) (be χ + π), {z | ⟪z, u ψ⟫ ≤ supportFn D ψ}

/-- The paper's `R_B = H_α(φ)° ∩ {p₂ > 0} ∖ B♯`. -/
def regionBH (θ φ : ℝ) (K B : Set ℝ²) : Set ℝ² :=
  (halfAlOpen θ φ K ∩ {z | 0 < z 1}) \ sharpB θ φ B

/-- The paper's `R_D = H_β(χ)° ∩ {p₂ > 0} ∖ D♯`. -/
def regionDH (θ χ : ℝ) (K D : Set ℝ²) : Set ℝ² :=
  (halfBeOpen θ χ K ∩ {z | 0 < z 1}) \ sharpD χ D

/-- The cut line `Π_α = {A_z(φ) = 0}`. -/
def cutAl (θ φ : ℝ) (K : Set ℝ²) : Set ℝ² := {z | wallAz θ K z φ = 0}

/-- The cut line `Π_β = {B_z(χ) = 0}`. -/
def cutBe (θ χ : ℝ) (K : Set ℝ²) : Set ℝ² := {z | wallBz θ K z χ = 0}

/-- **Lemma 19.2.2, half-plane description of `R_B`**: for `(K, B, D) ∈ L_θ(φ, χ)`,
`π/2 < θ < π`, `0 < φ < χ < θ`:
`B ⊆ B♯`; on the open wedge `H_α(φ)° ∩ {p₂ > 0}` the tangent cap `conv({X_α(φ)} ∪ B) ∖ B`
coincides with `H_α(φ)° ∩ {p₂ > 0} ∖ B♯`; the rest of the tangent cap lies on `Π_α` and the floor;
so the two descriptions of `R_B` agree up to a null set and have the same area. -/
theorem lem1922H_B (hθ1 : π / 2 < θ) (hθπ : θ < π) (hφ : 0 < φ) (hφχ : φ < χ) (hχ : χ < θ)
    (hTr : InTriplesI θ φ χ K B D) :
    B ⊆ sharpB θ φ B ∧
      regionB θ φ K B ∩ (halfAlOpen θ φ K ∩ {z | 0 < z 1}) = regionBH θ φ K B ∧
      regionBH θ φ K B ⊆ regionB θ φ K B ∧
      regionB θ φ K B \ regionBH θ φ K B ⊆ cutAl θ φ K ∪ {z | z 1 = 0} ∧
      regionB θ φ K B =ᵐ[volume] regionBH θ φ K B ∧
      volume.real (regionB θ φ K B) = volume.real (regionBH θ φ K B) := by
  have hpi := pi_pos
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) hθπ).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl hθπ
    rw [cos_pi] at this; linarith
  obtain ⟨hWB, -, -, -, -⟩ := lem1922 hθ1 hθπ hφ hφχ hχ hTr
  have hBc := hTr.body_B.isCompact
  have hBconv := hTr.body_B.convex
  have hBne := hTr.body_B.nonempty
  set a := al θ φ + π
  set b := 3 * π / 2
  have hba : b - a = θ - φ := by simp only [a, b, al]; ring
  have hab0 : 0 < b - a := by rw [hba]; linarith
  have hab1 : b - a < π := by rw [hba]; linarith
  have hsab : sin (b - a) ≠ 0 := (sin_pos_of_pos_of_lt_pi hab0 hab1).ne'
  have hXa : ⟪footAl θ K φ, u a⟫ = supportFn B a := by rw [← hWB]; exact inner_vtx2_u_left B a b
  have hXb : ⟪footAl θ K φ, u b⟫ = supportFn B b := by
    rw [← hWB]; exact inner_vtx2_u_right B hsab
  have hB3 : supportFn B b = 0 := by
    have := hTr.wallB_right
    rw [al_self, show π / 2 + π = 3 * π / 2 by ring, hTr.cap.supp_top] at this
    simp only [b]; linarith
  -- the paper's sets in the wedge form
  have hW : halfAlOpen θ φ K ∩ {z | 0 < z 1} = wedgeO B a b := by
    ext z
    simp only [halfAlOpen, wedgeO, wallAz, mem_inter_iff, mem_setOf_eq, inner_sub_left,
      inner_innerC_u_al hs hc K φ]
    rw [show u a = -u (al θ φ) from u_add_pi _, inner_neg_right, hB3,
      inner_u_three_pi_div_two']
    have := hTr.wallB_left
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have hS : sharpB θ φ B = sharp B a b := rfl
  have hR : regionBH θ φ K B = wedgeO B a b \ sharp B a b := by rw [regionBH, hW, hS]
  have hreg : regionB θ φ K B = convexHull ℝ (insert (footAl θ K φ) B) \ B := rfl
  have core1 := region_inter_wedge hBc hBconv hBne hab0 hab1 hXa hXb
  have core2 := region_diff_sub hBc hBconv hBne hab0 hab1 hXa hXb
  have core3 := region_ae_eq hBc hBconv hBne hab0 hab1 hXa hXb
  have hlines : {z : ℝ² | ⟪z, u a⟫ = supportFn B a} ∪ {z | ⟪z, u b⟫ = supportFn B b} ⊆
      cutAl θ φ K ∪ {z | z 1 = 0} := by
    rintro z (h | h)
    · left
      simp only [mem_setOf_eq, show u a = -u (al θ φ) from u_add_pi _, inner_neg_right] at h
      simp only [cutAl, wallAz, mem_setOf_eq, inner_sub_left, inner_innerC_u_al hs hc K φ]
      linarith [hTr.wallB_left]
    · right
      simp only [mem_setOf_eq, b, inner_u_three_pi_div_two'] at h
      simp only [mem_setOf_eq]
      rw [hB3] at h; linarith
  refine ⟨subset_sharp hBc hab0 hab1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hreg, hW, hR, core1]
  · rw [hreg, hR, ← core1]; exact inter_subset_left
  · rw [hreg, hR]; exact core2.trans hlines
  · rw [hreg, hR]; exact core3
  · rw [hreg, hR]; exact measureReal_congr core3

/-- **Lemma 19.2.2, half-plane description of `R_D`** (the mirror statement):
`D ⊆ D♯`; on the open wedge `H_β(χ)° ∩ {p₂ > 0}` the tangent cap `conv({X_β(χ)} ∪ D) ∖ D`
coincides with `H_β(χ)° ∩ {p₂ > 0} ∖ D♯`; the rest lies on `Π_β` and the floor; so the two
descriptions of `R_D` agree up to a null set and have the same area. -/
theorem lem1922H_D (hθ1 : π / 2 < θ) (hθπ : θ < π) (hφ : 0 < φ) (hφχ : φ < χ) (hχ : χ < θ)
    (hTr : InTriplesI θ φ χ K B D) :
    D ⊆ sharpD χ D ∧
      regionD θ χ K D ∩ (halfBeOpen θ χ K ∩ {z | 0 < z 1}) = regionDH θ χ K D ∧
      regionDH θ χ K D ⊆ regionD θ χ K D ∧
      regionD θ χ K D \ regionDH θ χ K D ⊆ cutBe θ χ K ∪ {z | z 1 = 0} ∧
      regionD θ χ K D =ᵐ[volume] regionDH θ χ K D ∧
      volume.real (regionD θ χ K D) = volume.real (regionDH θ χ K D) := by
  have hpi := pi_pos
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) hθπ).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl hθπ
    rw [cos_pi] at this; linarith
  obtain ⟨-, hWD, -, -, -⟩ := lem1922 hθ1 hθπ hφ hφχ hχ hTr
  have hDc := hTr.body_D.isCompact
  have hDconv := hTr.body_D.convex
  have hDne := hTr.body_D.nonempty
  set a := 3 * π / 2
  set b := be χ + π
  have hba : b - a = χ := by simp only [a, b, be]; ring
  have hab0 : 0 < b - a := by rw [hba]; linarith
  have hab1 : b - a < π := by rw [hba]; linarith
  have hsab : sin (b - a) ≠ 0 := (sin_pos_of_pos_of_lt_pi hab0 hab1).ne'
  have hXa : ⟪footBe θ K χ, u a⟫ = supportFn D a := by rw [← hWD]; exact inner_vtx2_u_left D a b
  have hXb : ⟪footBe θ K χ, u b⟫ = supportFn D b := by
    rw [← hWD]; exact inner_vtx2_u_right D hsab
  have hD3 : supportFn D a = 0 := by
    have := hTr.wallD_left
    rw [be_zero, show π / 2 + π = 3 * π / 2 by ring, hTr.cap.supp_top] at this
    simp only [a]; linarith
  have hW : halfBeOpen θ χ K ∩ {z | 0 < z 1} = wedgeO D a b := by
    ext z
    simp only [halfBeOpen, wedgeO, wallBz, mem_inter_iff, mem_setOf_eq, inner_sub_left,
      inner_innerC_u_be hs hc K χ]
    rw [show u b = -u (be χ) from u_add_pi _, inner_neg_right, hD3,
      inner_u_three_pi_div_two']
    have := hTr.wallD_right
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have hS : sharpD χ D = sharp D a b := rfl
  have hR : regionDH θ χ K D = wedgeO D a b \ sharp D a b := by rw [regionDH, hW, hS]
  have hreg : regionD θ χ K D = convexHull ℝ (insert (footBe θ K χ) D) \ D := rfl
  have core1 := region_inter_wedge hDc hDconv hDne hab0 hab1 hXa hXb
  have core2 := region_diff_sub hDc hDconv hDne hab0 hab1 hXa hXb
  have core3 := region_ae_eq hDc hDconv hDne hab0 hab1 hXa hXb
  have hlines : {z : ℝ² | ⟪z, u a⟫ = supportFn D a} ∪ {z | ⟪z, u b⟫ = supportFn D b} ⊆
      cutBe θ χ K ∪ {z | z 1 = 0} := by
    rintro z (h | h)
    · right
      simp only [mem_setOf_eq, a, inner_u_three_pi_div_two'] at h
      simp only [mem_setOf_eq]
      rw [hD3] at h; linarith
    · left
      simp only [mem_setOf_eq, show u b = -u (be χ) from u_add_pi _, inner_neg_right] at h
      simp only [cutBe, wallBz, mem_setOf_eq, inner_sub_left, inner_innerC_u_be hs hc K χ]
      linarith [hTr.wallD_right]
  refine ⟨subset_sharp hDc hab0 hab1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hreg, hW, hR, core1]
  · rw [hreg, hR, ← core1]; exact inter_subset_left
  · rw [hreg, hR]; exact core2.trans hlines
  · rw [hreg, hR]; exact core3
  · rw [hreg, hR]; exact measureReal_congr core3

end AngledSofa.Obtuse.PatternI.L1922H
