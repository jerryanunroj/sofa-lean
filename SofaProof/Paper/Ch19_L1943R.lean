import SofaProof.Paper.Ch19_L1943N
import SofaProof.Paper.JordanCurve

/-!
# Lemma 19.4.3 (Tail regions) for the printed regions `R_B`, `R_D`

**Section 19.2** defines `R_B` as "the open set bounded by the curve
`[Y_B, X_α(φ)] · [X_α(φ), Y'_B] · b̄_B`" (the bar denotes reversal; `R_B = ∅` if
`Y_B = Y'_B = X_α(φ)`), where `b_B` is the boundary arc of `B` with outer normals in
`(α(φ) + π, 3π/2)`, running from the lowest point `Y_B` of `B ∩ Π_α` to a point `Y'_B` of the
floor, and `R_D` by the analogous boundary `[Y'_D, X_β(χ)] · [X_β(χ), Y_D] · d_D`.
**Lemma 19.2.2** adds `R_B = H_α(φ)° ∩ {p₂ > 0} ∖ B♯`.
**Lemma 19.4.3.** "If `X_α(φ) ∈ K` and `B_K` meets `Π_α` and the floor, then, up to a null set,
`R_B = {z ∈ K : z₂ > 0, A_z(φ) > 0, A_z(t) < 0 for some t ∈ (φ, θ)}`, and `R_B ⊂ K`. The mirror
statement holds for `R_D`."

`Ch19_L1943N.lean` proves Lemma 19.4.3 for the tangent cap
`tailB θ φ K = conv({X_α(φ)} ∪ B_K) ∖ B_K`. Here the printed region itself is formalized and
identified.

## The printed region

* `arcB B a b`: the arc of `B` with outer normals in `(a, b)`: the points of `B` on a support
  line of normal `ψ ∈ (a, b)`, together with its end points `v⁺_B(a)` and `v⁻_B(b)`.
* `tailCurve B X a b = [v⁺_B(a), X] ∪ [X, v⁻_B(b)] ∪ arcB B a b`: the trace of the closed curve.
* `curveRB θ φ K = tailCurve B_K X_α(φ) (α(φ) + π) (3π/2)`, with `Y_B = v⁺_B(α(φ) + π)` and
  `Y'_B = v⁻_B(3π/2)` (as in `L1922.lem1922`); `curveRD θ χ K` likewise with
  `Y'_D = v⁺_D(3π/2)`, `Y_D = v⁻_D(β(χ) + π)`.
* `regionRB θ φ K = Jordan.inside (curveRB θ φ K)`: the open set bounded by the curve, i.e. the
  union of the bounded components of its complement (`Jordan.inside`, as in
  `Ch14_D1412.lean`). Likewise `regionRD`.

## Main results

For a compact convex nonempty `B` and a point `X` with `X · u_a = h_B(a)`, `X · u_b = h_B(b)`,
`0 < b − a < π`:
* `inside_tailCurve`: `inside(tailCurve B X a b) = wedge ∖ B♯` **exactly**, with
  `wedge = {z · u_a < h_B(a), z · u_b < h_B(b)}` and `B♯ = ⋂_{ψ ∈ [a, b]} H_B(ψ)`;
  `outside_tailCurve`: the outside is the rest of the complement;
  `isPreconnected_wedge_sharp`: this region is connected.

For a cap `K` (`IsCapI`), `π/2 < θ < π`, `0 < φ < θ` and `AdmAl θ φ K` (resp. `0 < χ < θ` and
`AdmBe θ χ K`), the hypotheses of `L1943N.lem1943_B`:
* `regionRB_eq`: Lemma 19.2.2 for `B_K`, exactly: `R_B = H_α(φ)° ∩ {p₂ > 0} ∖ B♯`
  (`L1922H.regionBH`); `R_B` is open, connected and bounded. Mirror: `regionRD_eq`.
* `regionRB_tailB`: `R_B = tailB ∩ (H_α(φ)° ∩ {p₂ > 0})`, so `R_B ⊆ tailB`; `tailB ∖ R_B` lies on
  `Π_α` and the floor; `tailB = R_B` up to a null set. Mirror: `regionRD_tailD`.
* `lem1943R_B`: **Lemma 19.4.3 for the printed `R_B`**: `R_B ⊆ K`, the printed set
  `{z ∈ K : z₂ > 0, A_z(φ) > 0, A_z(t) < 0 for some t ∈ (φ, θ)}` (`tailB'`) is contained in `R_B`,
  and the difference is null. Mirror: `lem1943R_D`.

## Proof

As printed ("`B♯ = B + C`; its boundary consists of `b_B` and the rays along the cone edges
starting at `Y_B`, `Y'_B`; thus `Ω ∖ B♯ = R_B`"), with the plane topology made explicit.
`U = wedge ∖ B♯` is open, misses the curve, is bounded (`U ⊆ conv({X} ∪ B)`, by
`L1922H.region_inter_wedge`), and its closure adds only points of the curve (`closure_sub`): in
cone coordinates `z = X + α (Y_B − X) + β (Y'_B − X)` a limit point has `α, β ≥ 0`,
`α + β ≤ 1`; for `α = 0` or `β = 0` it is on a segment, and otherwise it is a point of `B` that
is not interior to `B♯`, so it lies on a support line of normal in `(a, b)`
(`mem_interior_sharp`, by compactness of `[a, b]`). Hence `U` is open and closed in the
complement of the curve, and contains the components of its points. Every other point off the
curve starts a ray that avoids the curve (`not_isBounded_of_not_mem`): along `u_a` or `u_b`
outside the closed wedge, and along `−(u_a + u_b)` inside `B♯`. No Jordan curve theorem is
needed.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.L1943R

open Real Set Sofa MeasureTheory Bornology Metric AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.Obtuse.PatternI AngledSofa.Obtuse.PatternI.L1922H
open scoped RealInnerProductSpace ENNReal symmDiff

/-! ## The printed boundary curve -/

/-- The arc of `B` with outer normals in `(a, b)`, from `v⁺_B(a)` to `v⁻_B(b)`: the points of
`B` on a support line of normal `ψ ∈ (a, b)`, together with the two end points. -/
def arcB (B : Set ℝ²) (a b : ℝ) : Set ℝ² :=
  {vtxP B a, vtxM B b} ∪ {z | z ∈ B ∧ ∃ ψ ∈ Ioo a b, ⟪z, u ψ⟫ = supportFn B ψ}

/-- The closed curve `[v⁺_B(a), X] · [X, v⁻_B(b)] · (arc of B)⁻¹`, as a set. -/
def tailCurve (B : Set ℝ²) (X : ℝ²) (a b : ℝ) : Set ℝ² :=
  segment ℝ (vtxP B a) X ∪ segment ℝ X (vtxM B b) ∪ arcB B a b

theorem convex_inner_eq (w : ℝ²) (c : ℝ) : Convex ℝ {z : ℝ² | ⟪z, w⟫ = c} := by
  intro x hx y hy s t hs ht hst
  simp only [mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx, hy, ← add_mul, hst, one_mul]

theorem isOpen_wedgeO (B : Set ℝ²) (a b : ℝ) : IsOpen (wedgeO B a b) :=
  IsOpen.and (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const)

theorem isClosed_sharp (B : Set ℝ²) (a b : ℝ) : IsClosed (sharp B a b) :=
  isClosed_biInter fun _ _ => isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- A ray `p + t c`, `t ≥ 0`, with `c ≠ 0` is unbounded. -/
theorem not_isBounded_ray (p : ℝ²) {c : ℝ²} (hc : c ≠ 0) :
    ¬ IsBounded ((fun t : ℝ => p + t • c) '' Ici 0) := by
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
  set t := (|C| + ‖p‖ + 1) / ‖c‖
  have ht : 0 ≤ t := div_nonneg (by positivity) hcn.le
  have h1 := hC _ ⟨t, ht, rfl⟩
  have h2 : ‖t • c‖ ≤ ‖p + t • c‖ + ‖p‖ := by
    have := norm_sub_le (p + t • c) p
    rwa [add_sub_cancel_left] at this
  rw [norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hcn.ne'] at h2
  linarith [le_abs_self C]

/-- If a ray from `p ∉ J` avoids `J`, the component of `p` in `ℝ² ∖ J` is unbounded. -/
theorem not_isBounded_comp_of_ray {J : Set ℝ²} {p c : ℝ²} (hc : c ≠ 0) (hp : p ∉ J)
    (h : ∀ t : ℝ, 0 < t → p + t • c ∉ J) : ¬ IsBounded (connectedComponentIn Jᶜ p) := by
  intro hb
  have hpre : IsPreconnected ((fun t : ℝ => p + t • c) '' Ici 0) :=
    isPreconnected_Ici.image _ (by fun_prop)
  have hsub : (fun t : ℝ => p + t • c) '' Ici 0 ⊆ Jᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    rcases (mem_Ici.1 ht).eq_or_lt with h0 | h0
    · simp only [← h0, zero_smul, add_zero]; exact hp
    · exact h t h0
  have := hpre.subset_connectedComponentIn
    (show p ∈ (fun t : ℝ => p + t • c) '' Ici 0 from ⟨0, mem_Ici.2 le_rfl, by simp⟩) hsub
  exact not_isBounded_ray p hc (hb.subset this)

section Core

variable {B : Set ℝ²} {X : ℝ²} {a b : ℝ}
  (hB : IsCompact B) (hconv : Convex ℝ B) (hne : B.Nonempty)
  (hab0 : 0 < b - a) (hab1 : b - a < π)
  (hXa : ⟪X, u a⟫ = supportFn B a) (hXb : ⟪X, u b⟫ = supportFn B b)

include hab0 hab1 in
/-- `c = −(u_a + u_b)` points strictly into every half-plane `H_B(ψ)`, `ψ ∈ [a, b]`. -/
theorem inner_dir_neg {ψ : ℝ} (hψ : ψ ∈ Icc a b) : ⟪-(u a + u b), u ψ⟫ < 0 := by
  rw [inner_neg_left, inner_add_left, inner_u_u_sub, inner_u_u_sub, neg_lt_zero, cos_add_cos]
  have h1 : 0 < cos ((ψ - a + (ψ - b)) / 2) := by
    apply cos_pos_of_mem_Ioo; constructor <;> linarith [hψ.1, hψ.2]
  have h2 : 0 < cos ((ψ - a - (ψ - b)) / 2) := by
    apply cos_pos_of_mem_Ioo; constructor <;> linarith [hψ.1, hψ.2]
  positivity

include hB hne hXa in
/-- Points strictly beyond the line of normal `a` are not on the curve. -/
theorem not_mem_tailCurve_of_a {z : ℝ²} (hz : supportFn B a < ⟪z, u a⟫) :
    z ∉ tailCurve B X a b := by
  have hP := vtxP_mem hB hne a
  have hM := vtxM_mem hB hne b
  have hc := convex_inner_le (u a) (supportFn B a)
  rintro ((h | h) | h)
  · have := hc.segment_subset (le_supportFn hB hP a) hXa.le h
    simp only [mem_ofPred_eq] at this; linarith
  · have := hc.segment_subset hXa.le (le_supportFn hB hM a) h
    simp only [mem_ofPred_eq] at this; linarith
  · rcases h with (h | h) | ⟨h, -⟩
    · rw [h, inner_vtxP_u] at hz; linarith
    · rw [mem_singleton_iff] at h; rw [h] at hz; linarith [le_supportFn hB hM a]
    · linarith [le_supportFn hB h a]

include hB hne hXb in
/-- Points strictly beyond the line of normal `b` are not on the curve. -/
theorem not_mem_tailCurve_of_b {z : ℝ²} (hz : supportFn B b < ⟪z, u b⟫) :
    z ∉ tailCurve B X a b := by
  have hP := vtxP_mem hB hne a
  have hM := vtxM_mem hB hne b
  have hc := convex_inner_le (u b) (supportFn B b)
  rintro ((h | h) | h)
  · have := hc.segment_subset (le_supportFn hB hP b) hXb.le h
    simp only [mem_ofPred_eq] at this; linarith
  · have := hc.segment_subset hXb.le (le_supportFn hB hM b) h
    simp only [mem_ofPred_eq] at this; linarith
  · rcases h with (h | h) | ⟨h, -⟩
    · rw [h] at hz; linarith [le_supportFn hB hP b]
    · rw [mem_singleton_iff] at h; rw [h, inner_vtxM_u] at hz; linarith
    · linarith [le_supportFn hB h b]

include hab0 hXa hXb in
/-- Points strictly inside every half-plane `H_B(ψ)`, `ψ ∈ [a, b]`, are not on the curve. -/
theorem not_mem_tailCurve_of_lt {z : ℝ²} (hz : ∀ ψ ∈ Icc a b, ⟪z, u ψ⟫ < supportFn B ψ) :
    z ∉ tailCurve B X a b := by
  have hab : a ≤ b := by linarith
  have ha := hz a ⟨le_rfl, hab⟩
  have hb := hz b ⟨hab, le_rfl⟩
  rintro ((h | h) | h)
  · have := (convex_inner_eq (u a) (supportFn B a)).segment_subset (inner_vtxP_u B a) hXa h
    simp only [mem_ofPred_eq] at this; linarith
  · have := (convex_inner_eq (u b) (supportFn B b)).segment_subset hXb (inner_vtxM_u B b) h
    simp only [mem_ofPred_eq] at this; linarith
  · rcases h with (h | h) | ⟨-, ψ, hψ, hzψ⟩
    · rw [h, inner_vtxP_u] at ha; linarith
    · rw [mem_singleton_iff] at h; rw [h, inner_vtxM_u] at hb; linarith
    · linarith [hz ψ (Ioo_subset_Icc_self hψ)]

include hB hab0 hab1 hXa hXb in
/-- The curve does not meet `wedge ∖ B♯`. -/
theorem not_mem_tailCurve_of_mem {z : ℝ²} (hz : z ∈ wedgeO B a b \ sharp B a b) :
    z ∉ tailCurve B X a b := by
  obtain ⟨⟨ha, hb⟩, hs⟩ := hz
  rintro ((h | h) | h)
  · have := (convex_inner_eq (u a) (supportFn B a)).segment_subset (inner_vtxP_u B a) hXa h
    simp only [mem_ofPred_eq] at this; linarith
  · have := (convex_inner_eq (u b) (supportFn B b)).segment_subset hXb (inner_vtxM_u B b) h
    simp only [mem_ofPred_eq] at this; linarith
  · rcases h with (h | h) | ⟨h, -⟩
    · rw [h, inner_vtxP_u] at ha; linarith
    · rw [mem_singleton_iff] at h; rw [h, inner_vtxM_u] at hb; linarith
    · exact hs (subset_sharp hB hab0 hab1 h)

include hB hne hab0 in
/-- A point strictly inside every `H_B(ψ)`, `ψ ∈ [a, b]`, is an interior point of `B♯`. -/
theorem mem_interior_sharp {z : ℝ²} (hz : ∀ ψ ∈ Icc a b, ⟪z, u ψ⟫ < supportFn B ψ) :
    z ∈ interior (sharp B a b) := by
  have hcont : ContinuousOn (fun ψ => supportFn B ψ - ⟪z, u ψ⟫) (Icc a b) :=
    ((continuous_supportFn hB hne).sub (continuous_const.inner (by
      unfold u; fun_prop))).continuousOn
  obtain ⟨ψ0, hψ0, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : a ≤ b)) hcont
  set δ := supportFn B ψ0 - ⟪z, u ψ0⟫
  have hδ : 0 < δ := by simp only [δ]; linarith [hz ψ0 hψ0]
  refine mem_interior.2 ⟨ball z δ, fun w hw => ?_, isOpen_ball, mem_ball_self hδ⟩
  simp only [sharp, mem_iInter₂, mem_ofPred_eq]
  intro ψ hψ
  have h1 : ⟪w - z, u ψ⟫ ≤ ‖w - z‖ * ‖u ψ‖ := real_inner_le_norm _ _
  rw [norm_u, mul_one] at h1
  have h2 : ‖w - z‖ < δ := by rwa [mem_ball, dist_eq_norm] at hw
  have h3 := hmin hψ
  simp only [mem_ofPred_eq] at h3
  rw [inner_sub_left] at h1
  linarith

include hB hconv hne hab0 hab1 hXa hXb in
/-- **The closure of `wedge ∖ B♯` adds only points of the curve.** -/
theorem closure_sub {z : ℝ²} (hz : z ∈ closure (wedgeO B a b \ sharp B a b)) :
    z ∈ wedgeO B a b \ sharp B a b ∨ z ∈ tailCurve B X a b := by
  have hsab : sin (b - a) ≠ 0 := (sin_pos_of_pos_of_lt_pi hab0 hab1).ne'
  by_cases hXB : X ∈ B
  · -- the whole open wedge lies in `B♯`
    have hE : wedgeO B a b \ sharp B a b = ∅ := by
      ext w
      simp only [mem_sdiff, mem_empty_iff_false, iff_false, not_and, not_not]
      intro hw
      have := add_cone_mem_sharp hB hab0 hab1 hXB (c := w - X)
        (by rw [inner_sub_left]; linarith [hw.1]) (by rw [inner_sub_left]; linarith [hw.2])
      simpa using this
    rw [hE, closure_empty] at hz
    exact absurd hz (notMem_empty z)
  set P := vtxP B a
  set M := vtxM B b
  have hP := vtxP_mem hB hne a
  have hM := vtxM_mem hB hne b
  have hPa : ⟪P, u a⟫ = supportFn B a := inner_vtxP_u B a
  have hMb : ⟪M, u b⟫ = supportFn B b := inner_vtxM_u B b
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
  have hPXa : ⟪P - X, u a⟫ = 0 := by rw [inner_sub_left, hPa, hXa, sub_self]
  have hMXb : ⟪M - X, u b⟫ = 0 := by rw [inner_sub_left, hMb, hXb, sub_self]
  -- cone coordinates
  set α : ℝ² → ℝ := fun z => ⟪z - X, u b⟫ / ⟪P - X, u b⟫ with hαdef
  set β : ℝ² → ℝ := fun z => ⟪z - X, u a⟫ / ⟪M - X, u a⟫ with hβdef
  have hdec : ∀ w, w = X + α w • (P - X) + β w • (M - X) := by
    intro w
    have hd : w - X = α w • (P - X) + β w • (M - X) := by
      refine eq_of_inner_u_eq_two hsab ?_ ?_
      · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hPXa, mul_zero, zero_add,
          hβdef, div_mul_cancel₀ _ hMa.ne]
      · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hMXb, mul_zero, add_zero,
          hαdef, div_mul_cancel₀ _ hPb.ne]
    rw [add_assoc, ← hd]; abel
  have hcα : Continuous α := by
    simp only [hαdef]
    exact ((continuous_id.sub continuous_const).inner continuous_const).div_const _
  have hcβ : Continuous β := by
    simp only [hβdef]
    exact ((continuous_id.sub continuous_const).inner continuous_const).div_const _
  -- far points of the closed wedge lie in `B♯`
  have hbig : ∀ w, ⟪w, u a⟫ ≤ supportFn B a → ⟪w, u b⟫ ≤ supportFn B b → 1 < α w + β w →
      w ∈ sharp B a b := by
    intro w hwa hwb hs1
    have hα0 : 0 ≤ α w := div_nonneg_of_nonpos (by rw [inner_sub_left]; linarith) hPb.le
    have hβ0 : 0 ≤ β w := div_nonneg_of_nonpos (by rw [inner_sub_left]; linarith) hMa.le
    set s := α w + β w with hs
    have hpos : 0 < s := by linarith
    set y := (α w / s) • P + (β w / s) • M with hy
    have hyB : y ∈ B := hconv hP hM (div_nonneg hα0 hpos.le) (div_nonneg hβ0 hpos.le)
      (by rw [← add_div]; exact div_self hpos.ne')
    have e1 : s * (α w / s) = α w := by
      rw [mul_div_assoc', mul_div_right_comm, div_self hpos.ne', one_mul]
    have e2 : s * (β w / s) = β w := by
      rw [mul_div_assoc', mul_div_right_comm, div_self hpos.ne', one_mul]
    have hwy : w = (1 - s) • X + s • y := by
      conv_lhs => rw [hdec w]
      rw [hy, smul_add, smul_smul, smul_smul, e1, e2]
      module
    have hya := le_supportFn hB hyB a
    have hyb := le_supportFn hB hyB b
    have := add_cone_mem_sharp hB hab0 hab1 hyB (c := (s - 1) • (y - X))
      (by rw [real_inner_smul_left, inner_sub_left]
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      (by rw [real_inner_smul_left, inner_sub_left]
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    rw [hwy]
    convert this using 1
    module
  set U := wedgeO B a b \ sharp B a b
  set T : Set ℝ² := {w | ⟪w, u a⟫ ≤ supportFn B a} ∩ {w | ⟪w, u b⟫ ≤ supportFn B b} ∩
    {w | α w + β w ≤ 1}
  have hTc : IsClosed T :=
    ((isClosed_le (continuous_id.inner continuous_const) continuous_const).inter
      (isClosed_le (continuous_id.inner continuous_const) continuous_const)).inter
      (isClosed_le (hcα.add hcβ) continuous_const)
  have hUT : U ⊆ T := fun w hw =>
    ⟨⟨hw.1.1.le, hw.1.2.le⟩, not_lt.1 fun h => hw.2 (hbig w hw.1.1.le hw.1.2.le h)⟩
  have hzT : z ∈ T := closure_minimal hUT hTc hz
  have hH : IsCompact (convexHull ℝ (insert X B)) := isCompact_convexHull_insert hB hconv hne X
  have hUH : U ⊆ convexHull ℝ (insert X B) := by
    intro w hw
    rw [show U = _ from (region_inter_wedge hB hconv hne hab0 hab1 hXa hXb).symm] at hw
    exact hw.1.1
  have hzH : z ∈ convexHull ℝ (insert X B) := closure_minimal hUH hH.isClosed hz
  have hzI : z ∉ interior (sharp B a b) := by
    have : closure U ⊆ closure (sharp B a b)ᶜ := closure_mono fun w hw => hw.2
    rw [closure_compl] at this
    exact this hz
  obtain ⟨⟨hza, hzb⟩, hzs⟩ := hzT
  simp only [mem_ofPred_eq] at hza hzb hzs
  have hα0 : 0 ≤ α z := div_nonneg_of_nonpos (by rw [inner_sub_left]; linarith) hPb.le
  have hβ0 : 0 ≤ β z := div_nonneg_of_nonpos (by rw [inner_sub_left]; linarith) hMa.le
  by_cases hzU : z ∈ U
  · exact Or.inl hzU
  right
  rcases hα0.eq_or_lt with hα | hα
  · -- `z ∈ [X, M]`
    left; right
    rw [segment_eq_image']
    refine ⟨β z, ⟨hβ0, by linarith⟩, ?_⟩
    conv_rhs => rw [hdec z, ← hα, zero_smul, add_zero]
  rcases hβ0.eq_or_lt with hβ | hβ
  · -- `z ∈ [P, X]`
    left; left
    rw [segment_symm, segment_eq_image']
    refine ⟨α z, ⟨hα0, by linarith⟩, ?_⟩
    conv_rhs => rw [hdec z, ← hβ, zero_smul, add_zero]
  -- `z` is in the open wedge, hence in `B♯ ∩ conv({X} ∪ B) = B`, and on the arc
  have hzw : z ∈ wedgeO B a b := by
    constructor
    · have : ⟪z - X, u a⟫ < 0 := by
        have h := mul_neg_of_pos_of_neg hβ hMa
        simp only [hβdef] at h
        rwa [div_mul_cancel₀ _ hMa.ne] at h
      rw [inner_sub_left] at this; linarith
    · have : ⟪z - X, u b⟫ < 0 := by
        have h := mul_neg_of_pos_of_neg hα hPb
        simp only [hαdef] at h
        rwa [div_mul_cancel₀ _ hPb.ne] at h
      rw [inner_sub_left] at this; linarith
  have hzsh : z ∈ sharp B a b := by
    by_contra h; exact hzU ⟨hzw, h⟩
  have hzB : z ∈ B := hull_inter_sharp hB hconv hne hab0 hab1 hXa hXb hzH hzsh
  right
  by_contra harc
  apply hzI
  apply mem_interior_sharp hB hne hab0
  intro ψ hψ
  rcases (le_supportFn hB hzB ψ).lt_or_eq with h | h
  · exact h
  exfalso
  rcases hψ.1.eq_or_lt with h1 | h1
  · rw [← h1] at h; linarith [hzw.1]
  rcases hψ.2.eq_or_lt with h2 | h2
  · rw [h2] at h; linarith [hzw.2]
  exact harc (Or.inr ⟨hzB, ψ, ⟨h1, h2⟩, h⟩)

include hB hne hab0 hab1 hXa hXb in
/-- A point off the curve and outside `wedge ∖ B♯` lies in an unbounded component. -/
theorem not_isBounded_of_not_mem {p : ℝ²} (hp : p ∉ tailCurve B X a b)
    (hpU : p ∉ wedgeO B a b \ sharp B a b) :
    ¬ IsBounded (connectedComponentIn (tailCurve B X a b)ᶜ p) := by
  by_cases ha : supportFn B a ≤ ⟪p, u a⟫
  · refine not_isBounded_comp_of_ray (L1922H.u_ne_zero a) hp fun t ht => ?_
    apply not_mem_tailCurve_of_a hB hne hXa
    rw [inner_add_left, real_inner_smul_left, inner_u_u, mul_one]; linarith
  by_cases hb : supportFn B b ≤ ⟪p, u b⟫
  · refine not_isBounded_comp_of_ray (L1922H.u_ne_zero b) hp fun t ht => ?_
    apply not_mem_tailCurve_of_b hB hne hXb
    rw [inner_add_left, real_inner_smul_left, inner_u_u, mul_one]; linarith
  push Not at ha hb
  have hps : p ∈ sharp B a b := by by_contra h; exact hpU ⟨⟨ha, hb⟩, h⟩
  have hc : -(u a + u b) ≠ 0 := by
    intro h
    have := inner_dir_neg hab0 hab1 (ψ := a) ⟨le_rfl, by linarith⟩
    rw [h, inner_zero_left] at this; exact lt_irrefl _ this
  refine not_isBounded_comp_of_ray hc hp fun t ht => ?_
  apply not_mem_tailCurve_of_lt hab0 hXa hXb
  intro ψ hψ
  have h1 := (mem_iInter₂.1 hps) ψ hψ
  simp only [mem_ofPred_eq] at h1
  have h2 := inner_dir_neg hab0 hab1 hψ
  rw [inner_add_left, real_inner_smul_left]
  nlinarith

include hB hconv hne hab0 hab1 hXa hXb in
/-- **The region bounded by the curve** `[v⁺_B(a), X] · [X, v⁻_B(b)] · (arc of B)⁻¹` is
`wedge ∖ B♯`: the union of the bounded components of the complement of the curve is exactly
`{z · u_a < h_B(a), z · u_b < h_B(b)} ∖ ⋂_{ψ ∈ [a, b]} H_B(ψ)`. -/
theorem inside_tailCurve :
    Jordan.inside (tailCurve B X a b) = wedgeO B a b \ sharp B a b := by
  ext p
  constructor
  · rintro ⟨hp, hb⟩
    by_contra hU
    exact not_isBounded_of_not_mem hB hne hab0 hab1 hXa hXb hp hU hb
  · intro hU
    have hp := not_mem_tailCurve_of_mem hB hab0 hab1 hXa hXb hU
    refine ⟨hp, ?_⟩
    have hbdd : IsBounded (wedgeO B a b \ sharp B a b) := by
      refine (isCompact_convexHull_insert hB hconv hne X).isBounded.subset fun w hw => ?_
      rw [show wedgeO B a b \ sharp B a b = _ from
        (region_inter_wedge hB hconv hne hab0 hab1 hXa hXb).symm] at hw
      exact hw.1.1
    refine hbdd.subset ?_
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      ((isOpen_wedgeO B a b).sdiff (isClosed_sharp B a b)) ⟨p, mem_connectedComponentIn hp, hU⟩ ?_
    rintro z ⟨hzc, hzs⟩
    exact (closure_sub hB hconv hne hab0 hab1 hXa hXb hzc).resolve_right
      (connectedComponentIn_subset _ _ hzs)

include hB hconv hne hab0 hab1 hXa hXb in
/-- The outside of the curve is the rest of its complement. -/
theorem outside_tailCurve :
    Jordan.outside (tailCurve B X a b) = (tailCurve B X a b)ᶜ \ (wedgeO B a b \ sharp B a b) := by
  ext p
  constructor
  · rintro ⟨hp, hb⟩
    refine ⟨hp, fun hU => ?_⟩
    rw [← inside_tailCurve hB hconv hne hab0 hab1 hXa hXb] at hU
    exact hb hU.2
  · rintro ⟨hp, hU⟩
    exact ⟨hp, not_isBounded_of_not_mem hB hne hab0 hab1 hXa hXb hp hU⟩

include hab0 hab1 in
/-- `B♯ + C ⊆ B♯`, `C = {c · u_a ≤ 0, c · u_b ≤ 0}`. -/
theorem sharp_add_cone {z c : ℝ²} (hz : z ∈ sharp B a b) (hca : ⟪c, u a⟫ ≤ 0)
    (hcb : ⟪c, u b⟫ ≤ 0) : z + c ∈ sharp B a b := by
  simp only [sharp, mem_iInter₂, mem_ofPred_eq] at hz ⊢
  intro ψ hψ
  obtain ⟨s1, s2⟩ := sin_nonneg_of_mem hab0 hab1 hψ
  have hs : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi hab0 hab1
  have hc := inner_comb c a b ψ
  have h1 := mul_nonpos_of_nonneg_of_nonpos s1 hca
  have h2 := mul_nonpos_of_nonneg_of_nonpos s2 hcb
  have hcψ : ⟪c, u ψ⟫ ≤ 0 := by
    by_contra h
    push Not at h
    have := mul_pos hs h
    linarith
  rw [inner_add_left]
  linarith [hz ψ hψ]

include hB hconv hne hab0 hab1 hXa hXb in
/-- The region `wedge ∖ B♯` bounded by the curve is (pre)connected. -/
theorem isPreconnected_wedge_sharp : IsPreconnected (wedgeO B a b \ sharp B a b) := by
  by_cases hXB : X ∈ B
  · have hE : wedgeO B a b \ sharp B a b = ∅ := by
      ext w
      simp only [mem_sdiff, mem_empty_iff_false, iff_false, not_and, not_not]
      intro hw
      have := add_cone_mem_sharp hB hab0 hab1 hXB (c := w - X)
        (by rw [inner_sub_left]; linarith [hw.1]) (by rw [inner_sub_left]; linarith [hw.2])
      simpa using this
    rw [hE]; exact isPreconnected_empty
  set U := wedgeO B a b \ sharp B a b
  rcases U.eq_empty_or_nonempty with hU | ⟨y0, hy0⟩
  · rw [hU]; exact isPreconnected_empty
  have hXs : X ∉ sharp B a b := fun h =>
    hXB (hull_inter_sharp hB hconv hne hab0 hab1 hXa hXb
      (subset_convexHull ℝ _ (mem_insert _ _)) h)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isClosed_sharp B a b).isOpen_compl X hXs
  set V := ball X r ∩ wedgeO B a b
  have hVc : Convex ℝ V := by
    refine (convex_ball X r).inter ?_
    intro x hx y hy s t hs ht hst
    simp only [wedgeO, mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hx hy ⊢
    have key : ∀ p q c : ℝ, p < c → q < c → s * p + t * q < c := fun p q c hp hq => by
      have e : c = s * c + t * c := by rw [← add_mul, hst, one_mul]
      rcases hs.eq_or_lt with h | h
      · subst h; simp only [zero_add] at hst; subst hst; linarith
      · nlinarith [mul_lt_mul_of_pos_left hp h, mul_le_mul_of_nonneg_left hq.le ht]
    exact ⟨key _ _ _ hx.1 hy.1, key _ _ _ hx.2 hy.2⟩
  have hVU : V ⊆ U := fun w hw => ⟨hw.2, fun hs => hball hw.1 hs⟩
  -- points on the ray from `X` through a point of `U`
  have hray : ∀ y ∈ U, ∀ s : ℝ, 0 < s → s ≤ 1 → X + s • (y - X) ∈ U := by
    intro y hy s hs0 hs1
    have hya : ⟪y - X, u a⟫ < 0 := by rw [inner_sub_left]; linarith [hy.1.1]
    have hyb : ⟪y - X, u b⟫ < 0 := by rw [inner_sub_left]; linarith [hy.1.2]
    refine ⟨⟨?_, ?_⟩, fun hs => ?_⟩
    · rw [inner_add_left, real_inner_smul_left]; nlinarith
    · rw [inner_add_left, real_inner_smul_left]; nlinarith
    · apply hy.2
      have := sharp_add_cone hab0 hab1 hs (c := (1 - s) • (y - X))
        (by rw [real_inner_smul_left]; nlinarith) (by rw [real_inner_smul_left]; nlinarith)
      convert this using 1
      module
  have hnear : ∀ y ∈ U, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ X + t • (y - X) ∈ V := by
    intro y hy
    set n := ‖y - X‖
    refine ⟨r / (n + r), div_pos hr (by positivity), (div_le_one (by positivity)).2 (by
      linarith [norm_nonneg (y - X)]), ?_, (hray y hy _ (div_pos hr (by positivity))
      ((div_le_one (by positivity)).2 (by linarith [norm_nonneg (y - X)]))).1⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_pos hr (by positivity)).le]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (y - X)]
  obtain ⟨t0, -, -, hx0⟩ := hnear y0 hy0
  refine isPreconnected_of_forall (X + t0 • (y0 - X)) fun y hy => ?_
  obtain ⟨t, ht0, ht1, hwV⟩ := hnear y hy
  set w := X + t • (y - X)
  have hseg : segment ℝ w y ⊆ U := by
    rw [segment_eq_image']
    rintro _ ⟨l, ⟨hl0, hl1⟩, rfl⟩
    have e : w + l • (y - w) = X + (t + l * (1 - t)) • (y - X) := by
      simp only [w]; module
    show w + l • (y - w) ∈ U
    rw [e]
    exact hray y hy _ (by nlinarith) (by nlinarith)
  refine ⟨V ∪ segment ℝ w y, union_subset hVU hseg, Or.inl hx0, Or.inr (right_mem_segment _ _ _),
    ?_⟩
  exact hVc.isPreconnected.union w hwV (left_mem_segment _ _ _)
    (convex_segment w y).isPreconnected

end Core

/-! ## The tail regions of a cap -/

/-- A support point determines the support function. -/
theorem supportFn_eq_of_max' {S : Set ℝ²} {t : ℝ} {P : ℝ²} (hP : P ∈ S)
    (hub : ∀ p ∈ S, ⟪p, u t⟫ ≤ ⟪P, u t⟫) : supportFn S t = ⟪P, u t⟫ := by
  apply le_antisymm
  · exact csSup_le ⟨_, mem_image_of_mem _ hP⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hub p hp)
  · exact le_csSup ⟨_, by rintro _ ⟨p, hp, rfl⟩; exact hub p hp⟩ (mem_image_of_mem _ hP)

variable {θ φ χ : ℝ} {K : Set ℝ²}

/-- The printed boundary of `R_B` (Section 19.2):
`[Y_B, X_α(φ)] · [X_α(φ), Y'_B] · b̄_B` for `B = B_K`, with `Y_B = v⁺_B(α(φ) + π)` the lowest
point of `B ∩ Π_α`, `Y'_B = v⁻_B(3π/2)` the floor point of `B` nearest `X_α(φ)`, and `b_B` the
arc of `B` with outer normals in `(α(φ) + π, 3π/2)`. -/
def curveRB (θ φ : ℝ) (K : Set ℝ²) : Set ℝ² :=
  tailCurve (Bcut θ φ K) (footAl θ K φ) (al θ φ + π) (3 * π / 2)

/-- The printed boundary of `R_D`: `[Y'_D, X_β(χ)] · [X_β(χ), Y_D] · d_D` for `D = D_K`, with
`Y'_D = v⁺_D(3π/2)` on the floor, `Y_D = v⁻_D(β(χ) + π)` the lowest point of `D ∩ Π_β`, and `d_D`
the arc of `D` with outer normals in `(3π/2, β(χ) + π)`. -/
def curveRD (θ χ : ℝ) (K : Set ℝ²) : Set ℝ² :=
  tailCurve (DcutI χ K) (footBe θ K χ) (3 * π / 2) (be χ + π)

/-- **The printed `R_B`**: the open set bounded by `[Y_B, X_α(φ)] · [X_α(φ), Y'_B] · b̄_B`, i.e.
the union of the bounded components of the complement of the curve (`Jordan.inside`). -/
def regionRB (θ φ : ℝ) (K : Set ℝ²) : Set ℝ² := Jordan.inside (curveRB θ φ K)

/-- **The printed `R_D`**: the open set bounded by `[Y'_D, X_β(χ)] · [X_β(χ), Y_D] · d_D`. -/
def regionRD (θ χ : ℝ) (K : Set ℝ²) : Set ℝ² := Jordan.inside (curveRD θ χ K)

/-- The geometry of `B_K` under the `α`-half of Definition 19.4.1. -/
theorem setupB (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) (hφ0 : 0 < φ) (hφθ : φ < θ)
    (hadm : AdmAl θ φ K) :
    IsCompact (Bcut θ φ K) ∧ Convex ℝ (Bcut θ φ K) ∧ (Bcut θ φ K).Nonempty ∧
      ⟪footAl θ K φ, u (al θ φ + π)⟫ = supportFn (Bcut θ φ K) (al θ φ + π) ∧
      ⟪footAl θ K φ, u (3 * π / 2)⟫ = supportFn (Bcut θ φ K) (3 * π / 2) ∧
      halfAlOpen θ φ K ∩ {z | 0 < z 1} = wedgeO (Bcut θ φ K) (al θ φ + π) (3 * π / 2) ∧
      (∀ z, wallAz θ K z φ = supportFn (Bcut θ φ K) (al θ φ + π) - ⟪z, u (al θ φ + π)⟫) ∧
      supportFn (Bcut θ φ K) (3 * π / 2) = 0 := by
  have hs : sin (θ - φ) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  set B := Bcut θ φ K
  set X := footAl θ K φ
  have hBc : IsCompact B := isCompact_Bcut_of hK.isCompact
  have hBconv : Convex ℝ B := convex_Bcut_of hK.convex
  obtain ⟨p0, hp0, hp0A⟩ := hadm.wall
  obtain ⟨p1, hp1, hp11⟩ := hadm.floor
  have hXA : ⟪X, u (al θ φ)⟫ = ⟪innerC θ K φ, u (al θ φ)⟫ := by
    have := wallAz_footAl θ K φ
    rw [wallAz, inner_sub_left, sub_eq_zero] at this; exact this
  have hX1 : X 1 = 0 := footAl_one hs
  have hmemA : ∀ p ∈ B, 0 ≤ wallAz θ K p φ := fun p hp =>
    (mem_hpB_iff hθ1 hθπ p φ).1 (mem_iInter₂.1 hp.2 φ ⟨le_rfl, hφθ.le⟩)
  have hmem1 : ∀ p ∈ B, 0 ≤ p 1 := fun p hp => by
    have := (mem_hpB_iff hθ1 hθπ p θ).1 (mem_iInter₂.1 hp.2 θ ⟨hφθ.le, le_rfl⟩)
    rwa [wallAz_top hK hθ1 hθπ] at this
  have hua : ∀ z : ℝ², ⟪z, u (al θ φ + π)⟫ = -⟪z, u (al θ φ)⟫ := fun z => by
    rw [u_add_pi, inner_neg_right]
  have hW : ∀ z : ℝ², wallAz θ K z φ = ⟪X, u (al θ φ + π)⟫ - ⟪z, u (al θ φ + π)⟫ := fun z => by
    rw [wallAz, inner_sub_left, hua, hua, hXA]; ring
  have hXa : ⟪X, u (al θ φ + π)⟫ = supportFn B (al θ φ + π) := by
    rw [supportFn_eq_of_max' hp0 fun p hp => by linarith [hmemA p hp, hW p, hW p0]]
    linarith [hW p0]
  have hXb : ⟪X, u (3 * π / 2)⟫ = supportFn B (3 * π / 2) := by
    rw [supportFn_eq_of_max' hp1 fun p hp => by
      rw [inner_u_three_pi_div_two', inner_u_three_pi_div_two']; linarith [hmem1 p hp]]
    rw [inner_u_three_pi_div_two', inner_u_three_pi_div_two', hX1, hp11]
  refine ⟨hBc, hBconv, ⟨p0, hp0⟩, hXa, hXb, ?_, fun z => by rw [hW, hXa], by
    rw [← hXb, inner_u_three_pi_div_two', hX1, neg_zero]⟩
  ext z
  simp only [halfAlOpen, wedgeO, mem_inter_iff, mem_ofPred_eq, ← hXa, ← hXb, hW,
    inner_u_three_pi_div_two', hX1]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- The geometry of `D_K` under the `β`-half of Definition 19.4.1. -/
theorem setupD (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) (hχ0 : 0 < χ) (hχθ : χ < θ)
    (hadm : AdmBe θ χ K) :
    IsCompact (DcutI χ K) ∧ Convex ℝ (DcutI χ K) ∧ (DcutI χ K).Nonempty ∧
      ⟪footBe θ K χ, u (3 * π / 2)⟫ = supportFn (DcutI χ K) (3 * π / 2) ∧
      ⟪footBe θ K χ, u (be χ + π)⟫ = supportFn (DcutI χ K) (be χ + π) ∧
      halfBeOpen θ χ K ∩ {z | 0 < z 1} = wedgeO (DcutI χ K) (3 * π / 2) (be χ + π) ∧
      (∀ z, wallBz θ K z χ = supportFn (DcutI χ K) (be χ + π) - ⟪z, u (be χ + π)⟫) ∧
      supportFn (DcutI χ K) (3 * π / 2) = 0 := by
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi hχ0 (by linarith)).ne'
  set D := DcutI χ K
  set X := footBe θ K χ
  have hDc : IsCompact D := isCompact_DcutI_of hK.isCompact
  have hDconv : Convex ℝ D := convex_DcutI_of hK.convex
  obtain ⟨p0, hp0, hp0B⟩ := hadm.wall
  obtain ⟨p1, hp1, hp11⟩ := hadm.floor
  have hXB : ⟪X, u (be χ)⟫ = ⟪innerC θ K χ, u (be χ)⟫ := by
    have := wallBz_footBe θ K χ
    rw [wallBz, inner_sub_left, sub_eq_zero] at this; exact this
  have hX1 : X 1 = 0 := footBe_one hs
  have hmemB : ∀ p ∈ D, 0 ≤ wallBz θ K p χ := fun p hp =>
    (mem_hpD_iff hθ1 hθπ p χ).1 (mem_iInter₂.1 hp.2 χ ⟨hχ0.le, le_rfl⟩)
  have hmem1 : ∀ p ∈ D, 0 ≤ p 1 := fun p hp => by
    have := (mem_hpD_iff hθ1 hθπ p 0).1 (mem_iInter₂.1 hp.2 0 ⟨le_rfl, hχ0.le⟩)
    rwa [wallBz_zero hK hθ1 hθπ] at this
  have hub : ∀ z : ℝ², ⟪z, u (be χ + π)⟫ = -⟪z, u (be χ)⟫ := fun z => by
    rw [u_add_pi, inner_neg_right]
  have hW : ∀ z : ℝ², wallBz θ K z χ = ⟪X, u (be χ + π)⟫ - ⟪z, u (be χ + π)⟫ := fun z => by
    rw [wallBz, inner_sub_left, hub, hub, hXB]; ring
  have hXb : ⟪X, u (be χ + π)⟫ = supportFn D (be χ + π) := by
    rw [supportFn_eq_of_max' hp0 fun p hp => by linarith [hmemB p hp, hW p, hW p0]]
    linarith [hW p0]
  have hXa : ⟪X, u (3 * π / 2)⟫ = supportFn D (3 * π / 2) := by
    rw [supportFn_eq_of_max' hp1 fun p hp => by
      rw [inner_u_three_pi_div_two', inner_u_three_pi_div_two']; linarith [hmem1 p hp]]
    rw [inner_u_three_pi_div_two', inner_u_three_pi_div_two', hX1, hp11]
  refine ⟨hDc, hDconv, ⟨p0, hp0⟩, hXa, hXb, ?_, fun z => by rw [hW, hXb], by
    rw [← hXa, inner_u_three_pi_div_two', hX1, neg_zero]⟩
  ext z
  simp only [halfBeOpen, wedgeO, mem_inter_iff, mem_ofPred_eq, ← hXa, ← hXb, hW,
    inner_u_three_pi_div_two', hX1]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- **Lemma 19.2.2 for `B = B_K`, exactly**: the printed `R_B` (the open set bounded by
`[Y_B, X_α(φ)] · [X_α(φ), Y'_B] · b̄_B`) is `H_α(φ)° ∩ {p₂ > 0} ∖ B♯`, an open, connected,
bounded set, and the rest of the complement of the curve is its outside. -/
theorem regionRB_eq (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) (hφ0 : 0 < φ)
    (hφθ : φ < θ) (hadm : AdmAl θ φ K) :
    regionRB θ φ K = regionBH θ φ K (Bcut θ φ K) ∧
      Jordan.outside (curveRB θ φ K) = (curveRB θ φ K)ᶜ \ regionBH θ φ K (Bcut θ φ K) ∧
      IsOpen (regionRB θ φ K) ∧ IsPreconnected (regionRB θ φ K) ∧
      Bornology.IsBounded (regionRB θ φ K) := by
  obtain ⟨hBc, hBconv, hBne, hXa, hXb, hW, -, -⟩ := setupB hθ1 hθπ hK hφ0 hφθ hadm
  have hab0 : 0 < 3 * π / 2 - (al θ φ + π) := by simp only [al]; linarith
  have hab1 : 3 * π / 2 - (al θ φ + π) < π := by simp only [al]; linarith
  have hR : regionBH θ φ K (Bcut θ φ K) =
      wedgeO (Bcut θ φ K) (al θ φ + π) (3 * π / 2) \
        sharp (Bcut θ φ K) (al θ φ + π) (3 * π / 2) := by
    rw [regionBH, hW]; rfl
  have hin := inside_tailCurve hBc hBconv hBne hab0 hab1 hXa hXb
  refine ⟨by rw [regionRB, curveRB, hin, hR], by
    rw [curveRB, outside_tailCurve hBc hBconv hBne hab0 hab1 hXa hXb, hR], ?_, ?_, ?_⟩
  · rw [regionRB, curveRB, hin]; exact (isOpen_wedgeO _ _ _).sdiff (isClosed_sharp _ _ _)
  · rw [regionRB, curveRB, hin]; exact isPreconnected_wedge_sharp hBc hBconv hBne hab0 hab1 hXa hXb
  · rw [regionRB, curveRB, hin]
    refine (isCompact_convexHull_insert hBc hBconv hBne (footAl θ K φ)).isBounded.subset
      fun w hw => ?_
    rw [← region_inter_wedge hBc hBconv hBne hab0 hab1 hXa hXb] at hw
    exact hw.1.1

/-- **Lemma 19.2.2 for `D = D_K`, exactly**: the printed `R_D` (the open set bounded by
`[Y'_D, X_β(χ)] · [X_β(χ), Y_D] · d_D`) is `H_β(χ)° ∩ {p₂ > 0} ∖ D♯`, an open, connected, bounded
set, and the rest of the complement of the curve is its outside. -/
theorem regionRD_eq (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) (hχ0 : 0 < χ)
    (hχθ : χ < θ) (hadm : AdmBe θ χ K) :
    regionRD θ χ K = regionDH θ χ K (DcutI χ K) ∧
      Jordan.outside (curveRD θ χ K) = (curveRD θ χ K)ᶜ \ regionDH θ χ K (DcutI χ K) ∧
      IsOpen (regionRD θ χ K) ∧ IsPreconnected (regionRD θ χ K) ∧
      Bornology.IsBounded (regionRD θ χ K) := by
  obtain ⟨hDc, hDconv, hDne, hXa, hXb, hW, -, -⟩ := setupD hθ1 hθπ hK hχ0 hχθ hadm
  have hab0 : 0 < be χ + π - 3 * π / 2 := by simp only [be]; linarith
  have hab1 : be χ + π - 3 * π / 2 < π := by simp only [be]; linarith
  have hR : regionDH θ χ K (DcutI χ K) =
      wedgeO (DcutI χ K) (3 * π / 2) (be χ + π) \ sharp (DcutI χ K) (3 * π / 2) (be χ + π) := by
    rw [regionDH, hW]; rfl
  have hin := inside_tailCurve hDc hDconv hDne hab0 hab1 hXa hXb
  refine ⟨by rw [regionRD, curveRD, hin, hR], by
    rw [curveRD, outside_tailCurve hDc hDconv hDne hab0 hab1 hXa hXb, hR], ?_, ?_, ?_⟩
  · rw [regionRD, curveRD, hin]; exact (isOpen_wedgeO _ _ _).sdiff (isClosed_sharp _ _ _)
  · rw [regionRD, curveRD, hin]; exact isPreconnected_wedge_sharp hDc hDconv hDne hab0 hab1 hXa hXb
  · rw [regionRD, curveRD, hin]
    refine (isCompact_convexHull_insert hDc hDconv hDne (footBe θ K χ)).isBounded.subset
      fun w hw => ?_
    rw [← region_inter_wedge hDc hDconv hDne hab0 hab1 hXa hXb] at hw
    exact hw.1.1

/-- **The printed `R_B` and the tangent cap `tailB`**: `R_B ⊆ tailB = conv({X_α(φ)} ∪ B_K) ∖ B_K`,
the difference lies on the cut line `Π_α` and the floor, and the two agree up to a null set. -/
theorem regionRB_tailB (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) (hφ0 : 0 < φ)
    (hφθ : φ < θ) (hadm : AdmAl θ φ K) :
    regionRB θ φ K = tailB θ φ K ∩ (halfAlOpen θ φ K ∩ {z | 0 < z 1}) ∧
      regionRB θ φ K ⊆ tailB θ φ K ∧
      tailB θ φ K \ regionRB θ φ K ⊆ cutAl θ φ K ∪ {z | z 1 = 0} ∧
      tailB θ φ K =ᵐ[volume] regionRB θ φ K ∧ volume (tailB θ φ K ∆ regionRB θ φ K) = 0 := by
  obtain ⟨hBc, hBconv, hBne, hXa, hXb, hW, hwall, hB3⟩ := setupB hθ1 hθπ hK hφ0 hφθ hadm
  have hab0 : 0 < 3 * π / 2 - (al θ φ + π) := by simp only [al]; linarith
  have hab1 : 3 * π / 2 - (al θ φ + π) < π := by simp only [al]; linarith
  have hR : regionRB θ φ K =
      wedgeO (Bcut θ φ K) (al θ φ + π) (3 * π / 2) \
        sharp (Bcut θ φ K) (al θ φ + π) (3 * π / 2) := by
    rw [(regionRB_eq hθ1 hθπ hK hφ0 hφθ hadm).1, regionBH, hW]; rfl
  have hT : tailB θ φ K = convexHull ℝ (insert (footAl θ K φ) (Bcut θ φ K)) \ Bcut θ φ K := rfl
  have core1 := region_inter_wedge hBc hBconv hBne hab0 hab1 hXa hXb
  have core2 := region_diff_sub hBc hBconv hBne hab0 hab1 hXa hXb
  have core3 := region_ae_eq hBc hBconv hBne hab0 hab1 hXa hXb
  have hlines : {z : ℝ² | ⟪z, u (al θ φ + π)⟫ = supportFn (Bcut θ φ K) (al θ φ + π)} ∪
      {z | ⟪z, u (3 * π / 2)⟫ = supportFn (Bcut θ φ K) (3 * π / 2)} ⊆
      cutAl θ φ K ∪ {z | z 1 = 0} := by
    rintro z (h | h)
    · left
      simp only [cutAl, mem_ofPred_eq, hwall z]
      simp only [mem_ofPred_eq] at h; linarith
    · right
      simp only [mem_ofPred_eq, inner_u_three_pi_div_two', hB3] at h ⊢; linarith
  refine ⟨by rw [hR, hT, hW, core1], by rw [hR, hT, ← core1]; exact inter_subset_left,
    by rw [hR, hT]; exact core2.trans hlines, by rw [hR, hT]; exact core3, ?_⟩
  rw [hR, hT, symmDiff_def]
  exact measure_union_null (ae_eq_set.1 core3).1 (ae_eq_set.1 core3).2

/-- **The printed `R_D` and the tangent cap `tailD`** (the mirror of `regionRB_tailB`). -/
theorem regionRD_tailD (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) (hχ0 : 0 < χ)
    (hχθ : χ < θ) (hadm : AdmBe θ χ K) :
    regionRD θ χ K = tailD θ χ K ∩ (halfBeOpen θ χ K ∩ {z | 0 < z 1}) ∧
      regionRD θ χ K ⊆ tailD θ χ K ∧
      tailD θ χ K \ regionRD θ χ K ⊆ cutBe θ χ K ∪ {z | z 1 = 0} ∧
      tailD θ χ K =ᵐ[volume] regionRD θ χ K ∧ volume (tailD θ χ K ∆ regionRD θ χ K) = 0 := by
  obtain ⟨hDc, hDconv, hDne, hXa, hXb, hW, hwall, hD3⟩ := setupD hθ1 hθπ hK hχ0 hχθ hadm
  have hab0 : 0 < be χ + π - 3 * π / 2 := by simp only [be]; linarith
  have hab1 : be χ + π - 3 * π / 2 < π := by simp only [be]; linarith
  have hR : regionRD θ χ K =
      wedgeO (DcutI χ K) (3 * π / 2) (be χ + π) \ sharp (DcutI χ K) (3 * π / 2) (be χ + π) := by
    rw [(regionRD_eq hθ1 hθπ hK hχ0 hχθ hadm).1, regionDH, hW]; rfl
  have hT : tailD θ χ K = convexHull ℝ (insert (footBe θ K χ) (DcutI χ K)) \ DcutI χ K := rfl
  have core1 := region_inter_wedge hDc hDconv hDne hab0 hab1 hXa hXb
  have core2 := region_diff_sub hDc hDconv hDne hab0 hab1 hXa hXb
  have core3 := region_ae_eq hDc hDconv hDne hab0 hab1 hXa hXb
  have hlines : {z : ℝ² | ⟪z, u (3 * π / 2)⟫ = supportFn (DcutI χ K) (3 * π / 2)} ∪
      {z | ⟪z, u (be χ + π)⟫ = supportFn (DcutI χ K) (be χ + π)} ⊆
      cutBe θ χ K ∪ {z | z 1 = 0} := by
    rintro z (h | h)
    · right
      simp only [mem_ofPred_eq, inner_u_three_pi_div_two', hD3] at h ⊢; linarith
    · left
      simp only [cutBe, mem_ofPred_eq, hwall z]
      simp only [mem_ofPred_eq] at h; linarith
  refine ⟨by rw [hR, hT, hW, core1], by rw [hR, hT, ← core1]; exact inter_subset_left,
    by rw [hR, hT]; exact core2.trans hlines, by rw [hR, hT]; exact core3, ?_⟩
  rw [hR, hT, symmDiff_def]
  exact measure_union_null (ae_eq_set.1 core3).1 (ae_eq_set.1 core3).2

/-- **Lemma 19.4.3 (Tail regions)**, for the printed `R_B` (`π/2 < θ < π`, `0 < φ < θ`): if
`X_α(φ) ∈ K` and `B_K` meets `Π_α` and the floor, then for `R_B` the open set bounded by
`[Y_B, X_α(φ)] · [X_α(φ), Y'_B] · b̄_B`, up to a null set
`R_B = {z ∈ K : z₂ > 0, A_z(φ) > 0, A_z(t) < 0 for some t ∈ (φ, θ)}`, and `R_B ⊂ K`. More
precisely the printed set is contained in `R_B` and the difference is null. -/
theorem lem1943R_B (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) (hφ0 : 0 < φ)
    (hφθ : φ < θ) (hadm : AdmAl θ φ K) :
    regionRB θ φ K ⊆ K ∧ tailB' θ K φ ⊆ regionRB θ φ K ∧
      volume (regionRB θ φ K \ tailB' θ K φ) = 0 ∧
      regionRB θ φ K =ᵐ[volume] tailB' θ K φ ∧ volume (regionRB θ φ K ∆ tailB' θ K φ) = 0 := by
  obtain ⟨hsubK, hsub', hnull, -, -⟩ := L1943N.lem1943_B hθ1 hθπ hK hφ0 hφθ hadm
  obtain ⟨heq, hsub, -, -, -⟩ := regionRB_tailB hθ1 hθπ hK hφ0 hφθ hadm
  have hin : tailB' θ K φ ⊆ regionRB θ φ K := by
    intro z hz
    rw [heq]
    exact ⟨hsub' hz, hz.2.2.1, hz.2.1⟩
  have h1 : volume (regionRB θ φ K \ tailB' θ K φ) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left hsub) hnull
  have h2 : volume (tailB' θ K φ \ regionRB θ φ K) = 0 := by
    rw [sdiff_eq_empty.2 hin, measure_empty]
  refine ⟨hsub.trans hsubK, hin, h1, ae_eq_set.2 ⟨h1, h2⟩, ?_⟩
  rw [symmDiff_def]
  exact measure_union_null h1 h2

/-- **Lemma 19.4.3**, the mirror statement for the printed `R_D` (`π/2 < θ < π`, `0 < χ < θ`):
if `X_β(χ) ∈ K` and `D_K` meets `Π_β` and the floor, then for `R_D` the open set bounded by
`[Y'_D, X_β(χ)] · [X_β(χ), Y_D] · d_D`, up to a null set
`R_D = {z ∈ K : z₂ > 0, B_z(χ) > 0, B_z(t) < 0 for some t ∈ (0, χ)}`, and `R_D ⊂ K`; the printed
set is contained in `R_D` and the difference is null. -/
theorem lem1943R_D (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) (hχ0 : 0 < χ)
    (hχθ : χ < θ) (hadm : AdmBe θ χ K) :
    regionRD θ χ K ⊆ K ∧ tailD' θ K χ ⊆ regionRD θ χ K ∧
      volume (regionRD θ χ K \ tailD' θ K χ) = 0 ∧
      regionRD θ χ K =ᵐ[volume] tailD' θ K χ ∧ volume (regionRD θ χ K ∆ tailD' θ K χ) = 0 := by
  obtain ⟨hsubK, hsub', hnull, -, -⟩ := L1943N.lem1943_D hθ1 hθπ hK hχ0 hχθ hadm
  obtain ⟨heq, hsub, -, -, -⟩ := regionRD_tailD hθ1 hθπ hK hχ0 hχθ hadm
  have hin : tailD' θ K χ ⊆ regionRD θ χ K := by
    intro z hz
    rw [heq]
    exact ⟨hsub' hz, hz.2.2.1, hz.2.1⟩
  have h1 : volume (regionRD θ χ K \ tailD' θ K χ) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left hsub) hnull
  have h2 : volume (tailD' θ K χ \ regionRD θ χ K) = 0 := by
    rw [sdiff_eq_empty.2 hin, measure_empty]
  refine ⟨hsub.trans hsubK, hin, h1, ae_eq_set.2 ⟨h1, h2⟩, ?_⟩
  rw [symmDiff_def]
  exact measure_union_null h1 h2

end AngledSofa.Obtuse.PatternI.L1943R
