import SofaProof.Obtuse.PatternI.S1911Eq1913

/-!
# Lemma 19.5.2 (Early sign changes), as printed

"Put `u = |c|` and let `t*` be the time for a height `u/s²` to descend to zero at speed
`(1 + uz)/s` at height `z`. Then
`t* = s ∫₀^{u/s²} dz/(1 + uz) = −(2s/u) log s ≤ u`.  (19.11)
For a structured maximizer, `φ_F ≤ t*` and `θ − χ_G ≤ t*`."

The repository's closed form is `tStarI θ = −(2s/u) log s` (`S1959Defs.lean`), the bound
`t* ≤ u` is `tStarI_le` and the conclusion is `Lem1952 θ` (`lem1952_of`). This file adds the
two printed characterizations of `t*`:

* the integral of (19.11): `tStarI θ = s ∫₀^{u/s²} dz/(1 + uz)` (`tStarI_eq_integral`);
* the descent time: a height `z(t)` with `z(0) = u/s²` and `z' = −(1 + uz)/s` reaches zero
  exactly at `t*`, and is positive before (`descent_tStarI`, for every solution of the ODE on
  `ℝ`; `exists_descent` gives the explicit solution).

The angle range is that of Section 19.5, `π/2 < θ ≤ θc`; the characterizations of `t*` hold on
`π/2 < θ < π`.

## Main results

* `Ch19L1952I.tStarI_eq_integral`, `Ch19L1952I.descent_tStarI`, `Ch19L1952I.exists_descent`.
* `Ch19L1952I.lemma_19_5_2`: **Lemma 19.5.2**, all of it.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch19L1952I

open Real Set MeasureTheory intervalIntegral

variable {θ : ℝ}

/-- `∫₀^a dz/(1 + uz) = log(1 + ua)/u` for `u > 0`, `a ≥ 0`. -/
theorem integral_inv_one_add_mul {u a : ℝ} (hu : 0 < u) (ha : 0 ≤ a) :
    ∫ z in (0 : ℝ)..a, 1 / (1 + u * z) = Real.log (1 + u * a) / u := by
  have hpos : ∀ z ∈ uIcc 0 a, 0 < 1 + u * z := by
    intro z hz
    rw [uIcc_of_le ha] at hz
    nlinarith [hz.1]
  have hd : ∀ z ∈ uIcc 0 a, HasDerivAt (fun z => Real.log (1 + u * z) / u)
      (1 / (1 + u * z)) z := by
    intro z hz
    have h1 : HasDerivAt (fun z => 1 + u * z) u z := by
      simpa using ((hasDerivAt_id z).const_mul u).const_add 1
    have h2 := (h1.log (hpos z hz).ne').div_const u
    exact h2.congr_deriv (by field_simp)
  have hint : IntervalIntegrable (fun z => 1 / (1 + u * z)) volume 0 a := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro z hz; exact (hpos z hz).ne'
  rw [integral_eq_sub_of_hasDerivAt hd hint]
  simp

/-- **(19.11)**, the integral: `t* = s ∫₀^{u/s²} dz/(1 + uz) = −(2s/u) log s`, `u = |c|`. -/
theorem tStarI_eq_integral (hθ1 : π / 2 < θ) (hθπ : θ < π) :
    tStarI θ = sin θ * ∫ z in (0 : ℝ)..|cos θ| / sin θ ^ 2, 1 / (1 + |cos θ| * z) := by
  have hs := sin_pos_of_obtuse hθ1 hθπ
  have hu := abs_cos_pos_of_obtuse hθ1 hθπ
  rw [integral_inv_one_add_mul hu (by positivity)]
  have h1 : 1 + |cos θ| * (|cos θ| / sin θ ^ 2) = (sin θ ^ 2)⁻¹ := by
    have : |cos θ| ^ 2 = 1 - sin θ ^ 2 := by rw [sq_abs]; linarith [sin_sq_add_cos_sq θ]
    field_simp
    nlinarith
  rw [h1, Real.log_inv, Real.log_pow, tStarI]
  push_cast
  field_simp

/-- The explicit descent: `z(t) = ((1 + u²/s²) e^{−ut/s} − 1)/u`. -/
def descentZ (θ t : ℝ) : ℝ :=
  ((1 + |cos θ| ^ 2 / sin θ ^ 2) * Real.exp (-(|cos θ| * t / sin θ)) - 1) / |cos θ|

theorem hasDerivAt_descentZ (hθ1 : π / 2 < θ) (hθπ : θ < π) (t : ℝ) :
    HasDerivAt (descentZ θ) (-(1 + |cos θ| * descentZ θ t) / sin θ) t := by
  have hs := sin_pos_of_obtuse hθ1 hθπ
  have hu := abs_cos_pos_of_obtuse hθ1 hθπ
  have h1 : HasDerivAt (fun t => -(|cos θ| * t / sin θ)) (-(|cos θ| * 1 / sin θ)) t :=
    (((hasDerivAt_id t).const_mul |cos θ|).div_const (sin θ)).neg
  have h2 := ((h1.exp.const_mul (1 + |cos θ| ^ 2 / sin θ ^ 2)).sub_const 1).div_const |cos θ|
  refine h2.congr_deriv ?_
  unfold descentZ
  field_simp
  ring

/-- Uniqueness: every solution of `z' = −(1 + uz)/s` on `ℝ` with `z(0) = u/s²` is
`descentZ θ`. Indeed `(1 + uz) e^{ut/s}` has derivative zero. -/
theorem eq_descentZ (hθ1 : π / 2 < θ) (hθπ : θ < π) {z : ℝ → ℝ}
    (h0 : z 0 = |cos θ| / sin θ ^ 2)
    (hz : ∀ t, HasDerivAt z (-(1 + |cos θ| * z t) / sin θ) t) : z = descentZ θ := by
  have hs := sin_pos_of_obtuse hθ1 hθπ
  have hu := abs_cos_pos_of_obtuse hθ1 hθπ
  set u := |cos θ|
  set s := sin θ
  let w : ℝ → ℝ := fun t => (1 + u * z t) * Real.exp (u * t / s)
  have hw : ∀ t, HasDerivAt w 0 t := by
    intro t
    have he : HasDerivAt (fun t => Real.exp (u * t / s)) (Real.exp (u * t / s) * (u * 1 / s)) t :=
      (((hasDerivAt_id t).const_mul u).div_const s).exp
    have h := (((hz t).const_mul u).const_add 1).mul he
    refine h.congr_deriv ?_
    field_simp
    ring
  have hconst : ∀ t, w t = w 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hw t).differentiableAt) (fun t => (hw t).deriv) t 0
  funext t
  have ht := hconst t
  simp only [w, h0, mul_zero, zero_div, Real.exp_zero, mul_one] at ht
  have hE : 0 < Real.exp (u * t / s) := Real.exp_pos _
  have hz' : z t = ((1 + u * (u / s ^ 2)) * Real.exp (-(u * t / s)) - 1) / u := by
    rw [Real.exp_neg, ← ht]
    field_simp
    ring
  rw [hz']
  unfold descentZ
  congr 2
  ring

theorem descentZ_zero (hθ1 : π / 2 < θ) (hθπ : θ < π) : descentZ θ 0 = |cos θ| / sin θ ^ 2 := by
  have hs := sin_pos_of_obtuse hθ1 hθπ
  have hu := abs_cos_pos_of_obtuse hθ1 hθπ
  unfold descentZ
  simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
  field_simp
  ring

/-- `1 + u²/s² = 1/s²`. -/
theorem one_add_sq_div (hθ1 : π / 2 < θ) (hθπ : θ < π) :
    1 + |cos θ| ^ 2 / sin θ ^ 2 = 1 / sin θ ^ 2 := by
  have hs := sin_pos_of_obtuse hθ1 hθπ
  have : |cos θ| ^ 2 = 1 - sin θ ^ 2 := by rw [sq_abs]; linarith [sin_sq_add_cos_sq θ]
  rw [this]
  field_simp
  ring

/-- `z(t) = 0` exactly at `t = t*`, and `z > 0` before. -/
theorem descentZ_pos_iff (hθ1 : π / 2 < θ) (hθπ : θ < π) (t : ℝ) :
    (0 < descentZ θ t ↔ t < tStarI θ) ∧ (descentZ θ t = 0 ↔ t = tStarI θ) := by
  have hs := sin_pos_of_obtuse hθ1 hθπ
  have hu := abs_cos_pos_of_obtuse hθ1 hθπ
  have key : descentZ θ t = (Real.exp (-(|cos θ| * t / sin θ) - 2 * Real.log (sin θ)) - 1) /
      |cos θ| := by
    unfold descentZ
    rw [one_add_sq_div hθ1 hθπ, Real.exp_sub, show 2 * Real.log (sin θ) = Real.log (sin θ ^ 2) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    ring
  have harg : ∀ t, -(|cos θ| * t / sin θ) - 2 * Real.log (sin θ) =
      |cos θ| / sin θ * (tStarI θ - t) := by
    intro t
    unfold tStarI
    field_simp
    ring
  have hk : 0 < |cos θ| / sin θ := div_pos hu hs
  rw [key, harg]
  constructor
  · rw [div_pos_iff_of_pos_right hu, sub_pos, Real.one_lt_exp_iff]
    constructor
    · intro h; nlinarith [(mul_pos_iff_of_pos_left hk).1 h]
    · intro h; exact mul_pos hk (by linarith)
  · rw [div_eq_zero_iff, or_iff_left hu.ne', sub_eq_zero, Real.exp_eq_one_iff,
      mul_eq_zero, or_iff_right hk.ne', sub_eq_zero, eq_comm]

/-- **The descent time** of Lemma 19.5.2: a height `z` with `z(0) = u/s²` descending at speed
`(1 + uz)/s` (`z' = −(1 + uz)/s` on `ℝ`) is positive on `[0, t*)` and reaches zero exactly at
`t = t*`. -/
theorem descent_tStarI (hθ1 : π / 2 < θ) (hθπ : θ < π) {z : ℝ → ℝ}
    (h0 : z 0 = |cos θ| / sin θ ^ 2)
    (hz : ∀ t, HasDerivAt z (-(1 + |cos θ| * z t) / sin θ) t) :
    (∀ t ∈ Ico 0 (tStarI θ), 0 < z t) ∧ (∀ t, z t = 0 ↔ t = tStarI θ) := by
  rw [eq_descentZ hθ1 hθπ h0 hz]
  exact ⟨fun t ht => ((descentZ_pos_iff hθ1 hθπ t).1).2 ht.2,
    fun t => (descentZ_pos_iff hθ1 hθπ t).2⟩

/-- The descent exists (the explicit solution `descentZ`). -/
theorem exists_descent (hθ1 : π / 2 < θ) (hθπ : θ < π) :
    ∃ z : ℝ → ℝ, z 0 = |cos θ| / sin θ ^ 2 ∧
      (∀ t, HasDerivAt z (-(1 + |cos θ| * z t) / sin θ) t) :=
  ⟨descentZ θ, descentZ_zero hθ1 hθπ, hasDerivAt_descentZ hθ1 hθπ⟩

/-- **Lemma 19.5.2** (Early sign changes), as printed, for `π/2 < θ ≤ θc` (Section 19.5). With
`u = |c|`, the descent time `t*` of the height `u/s²` at speed `(1 + uz)/s` is `tStarI θ`:
every solution of the descent reaches zero exactly at `tStarI θ` and is positive before;
(19.11) `t* = s ∫₀^{u/s²} dz/(1 + uz) = −(2s/u) log s ≤ u`; and for a structured maximizer
with switches `φ_F`, `χ_G` as in (K4), `φ_F ≤ t*` and `θ − χ_G ≤ t*`. -/
theorem lemma_19_5_2 (hθ1 : π / 2 < θ) (hθc : θ ≤ θc) :
    (∃ z : ℝ → ℝ, z 0 = |cos θ| / sin θ ^ 2 ∧
      (∀ t, HasDerivAt z (-(1 + |cos θ| * z t) / sin θ) t)) ∧
    (∀ z : ℝ → ℝ, z 0 = |cos θ| / sin θ ^ 2 →
      (∀ t, HasDerivAt z (-(1 + |cos θ| * z t) / sin θ) t) →
      (∀ t ∈ Ico 0 (tStarI θ), 0 < z t) ∧ (∀ t, z t = 0 ↔ t = tStarI θ)) ∧
    tStarI θ = sin θ * (∫ z in (0 : ℝ)..|cos θ| / sin θ ^ 2, 1 / (1 + |cos θ| * z)) ∧
    tStarI θ = -(2 * sin θ / |cos θ|) * Real.log (sin θ) ∧
    tStarI θ ≤ |cos θ| ∧
    ∀ K : Set ℝ², IsStructuredMax θ K → ∀ φF χG : ℝ, ZerosI θ K φF χG →
      φF ≤ tStarI θ ∧ θ - χG ≤ tStarI θ := by
  have hθπ : θ < π := hθc.trans_lt (θc_lt_θq.trans θq_lt_pi)
  exact ⟨exists_descent hθ1 hθπ, fun z h0 hz => descent_tStarI hθ1 hθπ h0 hz,
    tStarI_eq_integral hθ1 hθπ, rfl, tStarI_le hθ1 hθπ, lem1952_of hθ1 hθπ (eq1913 θ hθ1 hθc)⟩

end AngledSofa.Obtuse.PatternI.Ch19L1952I
