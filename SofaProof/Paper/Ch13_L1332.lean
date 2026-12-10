import SofaProof.Paper.Ch13_L1325
import SofaProof.ObtuseMono.SliceArea

/-!
# Lemma 13.3.2 (Half-width) for a general balanced datum

A balanced datum (Definition 13.3.1) is an arm-length function `f` (Definition 13.2.3) with
`0 < φ < θ/2`, `φ < ψ ≤ θ - φ`, the density table (13.3) for `ρ_β`, and the junction equation
`E_D(ψ) = q(θ - φ)`.  Lemma 13.3.2: with `x₀ = q₁(θ/2)` (the axis of symmetry, Lemma 13.2.4(e))
and `ℓ = ∫_0^θ ρ_β cos t dt`,

* `ℓ = x₀ - E_D(0)₁`, and consequently
* `c_β(0) = (x₀ - ℓ, 1)`, `c_α(θ) = (x₀ + ℓ, 1)`, `c_β(θ) = (x₀ - 2ℓ, 0)`,
  `c_α(0) = (x₀ + 2ℓ, 0)`, `E_D(0) = (x₀ - ℓ, 0)`, `E_B(θ) = (x₀ + ℓ, 0)`.

The arm length is taken in the generality of `Ch13_L1325.lean`: `f` is continuous with
`f(0) = 1/s`, it has a derivative `f'` off a countable set `S` of breaks in `(0, θ)`, and `f'` is
integrable on `[0, θ]`.  This contains the continuous, piecewise real-analytic arm lengths of
Definition 13.2.3.  The table (13.3) is required at every time off the breaks and their mirror
images (`ρ_β` involves `f'(θ - t)`); at the breaks the paper reads it through one-sided limits,
which a countable set does not see.  The table is `ObtuseMono.rhoB`.
-/

noncomputable section

namespace AngledSofa

namespace Ch13

open Real Set MeasureTheory FiveSofa ObtuseMono

/-- **A balanced datum** (Definition 13.3.1) `(f; φ, ψ)`, for an arm length `f` with derivative
`f'` off the countable set `S` of breaks. -/
structure BalancedDatum (θ : ℝ) (f f' : ℝ → ℝ) (φ ψ : ℝ) (S : Set ℝ) : Prop where
  hθ : 0 < θ
  hθπ : θ < π
  hf : Continuous f
  hS : S.Countable
  hd : ∀ r ∈ Ioo 0 θ \ S, HasDerivAt f (f' r) r
  hi : IntervalIntegrable f' volume 0 θ
  hf0 : f 0 = 1 / sin θ
  hφ : 0 < φ
  hφθ : φ < θ / 2
  hφψ : φ < ψ
  hψ : ψ ≤ θ - φ
  /-- The density table (13.3), off the breaks and their mirror images. -/
  hrho : ∀ r ∈ Ioo 0 θ \ (S ∪ (fun r => θ - r) '' S), rhoBeta θ f f' r = rhoB θ φ ψ f r
  /-- The junction equation `E_D(ψ) = q(θ - φ)`. -/
  junction1 : ED1 θ f ψ = Q1 θ f (θ - φ)
  junction2 : ED2 θ f ψ = Q2 θ f (θ - φ)

namespace BalancedDatum

variable {θ : ℝ} {f f' : ℝ → ℝ} {φ ψ : ℝ} {S : Set ℝ} (D : BalancedDatum θ f f' φ ψ S)
include D

set_option linter.unusedSectionVars false

theorem hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi D.hθ D.hθπ).ne'

theorem breaks_countable : (S ∪ (fun r => θ - r) '' S).Countable :=
  countable_breaks (θ := θ) D.hS

theorem rhoB_I {t : ℝ} (ht : t < φ) : rhoB θ φ ψ f t = 1 / 2 := by simp [rhoB, ht]

theorem rhoB_II {t : ℝ} (h1 : φ ≤ t) (h2 : t ≤ ψ) : rhoB θ φ ψ f t = (1 + Fa θ f t) / 2 := by
  simp [rhoB, not_lt.2 h1, h2]

theorem rhoB_III {t : ℝ} (h1 : ψ < t) (h2 : t ≤ θ - φ) : rhoB θ φ ψ f t = Fa θ f t := by
  simp [rhoB, not_lt.2 (D.hφψ.le.trans h1.le), not_le.2 h1, h2]

theorem rhoB_V {t : ℝ} (h1 : θ - φ < t) : rhoB θ φ ψ f t = 0 := by
  simp [rhoB, not_lt.2 (D.hφψ.le.trans (D.hψ.trans h1.le)), not_le.2 (D.hψ.trans_lt h1),
    not_le.2 h1]

theorem intervalIntegrable_rhoB_mul {w : ℝ → ℝ} (hw : Continuous w) :
    IntervalIntegrable (fun t => rhoB θ φ ψ f t * w t) volume 0 θ := by
  have hF := continuous_Fa (θ := θ) D.hf
  have h1 : IntervalIntegrable (fun t => rhoB θ φ ψ f t * w t) volume 0 φ :=
    intervalIntegrable_of_eqOn_Ioo (k := fun t => 1 / 2 * w t) D.hφ.le
      (by fun_prop) fun t ht => by rw [D.rhoB_I ht.2]
  have h2 : IntervalIntegrable (fun t => rhoB θ φ ψ f t * w t) volume φ ψ :=
    intervalIntegrable_of_eqOn_Ioo (k := fun t => (1 + Fa θ f t) / 2 * w t) D.hφψ.le
      (Continuous.continuousOn (by fun_prop)) fun t ht => by rw [D.rhoB_II ht.1.le ht.2.le]
  have h3 : IntervalIntegrable (fun t => rhoB θ φ ψ f t * w t) volume ψ (θ - φ) :=
    intervalIntegrable_of_eqOn_Ioo (k := fun t => Fa θ f t * w t) D.hψ
      (Continuous.continuousOn (by fun_prop)) fun t ht => by rw [D.rhoB_III ht.1 ht.2.le]
  have h4 : IntervalIntegrable (fun t => rhoB θ φ ψ f t * w t) volume (θ - φ) θ :=
    intervalIntegrable_of_eqOn_Ioo (k := fun _ => 0) (by linarith [D.hφ])
      (by fun_prop) fun t ht => by rw [D.rhoB_V ht.1, zero_mul]
  exact ((h1.trans h2).trans h3).trans h4

theorem intervalIntegrable_rhoB_mul' {w : ℝ → ℝ} (hw : Continuous w) {x y : ℝ}
    (hx : x ∈ Icc 0 θ) (hy : y ∈ Icc 0 θ) :
    IntervalIntegrable (fun t => rhoB θ φ ψ f t * w t) volume x y :=
  (D.intervalIntegrable_rhoB_mul hw).mono_set (by
    rw [uIcc_of_le D.hθ.le]
    exact uIcc_subset_Icc hx hy)

theorem intervalIntegrable_one_sub_rhoB_mul {w : ℝ → ℝ} (hw : Continuous w) {x y : ℝ}
    (hx : x ∈ Icc 0 θ) (hy : y ∈ Icc 0 θ) :
    IntervalIntegrable (fun t => (1 - rhoB θ φ ψ f t) * w t) volume x y := by
  have := (hw.intervalIntegrable x y).sub (D.intervalIntegrable_rhoB_mul' hw hx hy)
  refine this.congr fun t _ => ?_
  show w t - rhoB θ φ ψ f t * w t = _
  ring

/-- The balance law in integrated form:
`∫_0^{θ-φ} ρ_β w = ∫_0^ψ (1 - ρ_β) w + ∫_φ^{θ-φ} F w`. -/
theorem balance {w : ℝ → ℝ} (hw : Continuous w) :
    ∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * w t =
      (∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * w t) + ∫ t in φ..(θ - φ), Fa θ f t * w t := by
  have hF := continuous_Fa (θ := θ) D.hf
  have hFw : Continuous fun t => Fa θ f t * w t := by fun_prop
  have m0 : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, D.hθ.le⟩
  have mφ : φ ∈ Icc 0 θ := ⟨D.hφ.le, by linarith [D.hφθ, D.hθ]⟩
  have mψ : ψ ∈ Icc 0 θ := ⟨D.hφ.le.trans D.hφψ.le, D.hψ.trans (by linarith [D.hφ])⟩
  have mχ : θ - φ ∈ Icc 0 θ := ⟨by linarith [D.hφθ, D.hφ], by linarith [D.hφ]⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := φ)
      (D.intervalIntegrable_rhoB_mul' hw m0 mφ) (D.intervalIntegrable_rhoB_mul' hw mφ mχ),
    ← intervalIntegral.integral_add_adjacent_intervals (b := ψ)
      (D.intervalIntegrable_rhoB_mul' hw mφ mψ) (D.intervalIntegrable_rhoB_mul' hw mψ mχ),
    ← intervalIntegral.integral_add_adjacent_intervals (b := φ)
      (D.intervalIntegrable_one_sub_rhoB_mul hw m0 mφ)
      (D.intervalIntegrable_one_sub_rhoB_mul hw mφ mψ),
    ← intervalIntegral.integral_add_adjacent_intervals (b := ψ)
      (hFw.intervalIntegrable φ ψ) (hFw.intervalIntegrable ψ (θ - φ))]
  have e1 : ∫ t in (0 : ℝ)..φ, rhoB θ φ ψ f t * w t =
      ∫ t in (0 : ℝ)..φ, (1 - rhoB θ φ ψ f t) * w t :=
    integral_congr_Ioo D.hφ.le fun t ht => by rw [D.rhoB_I ht.2]; ring
  have e2 : ∫ t in φ..ψ, rhoB θ φ ψ f t * w t =
      ∫ t in φ..ψ, ((1 - rhoB θ φ ψ f t) * w t + Fa θ f t * w t) :=
    integral_congr_Ioo D.hφψ.le fun t ht => by rw [D.rhoB_II ht.1.le ht.2.le]; ring
  have e3 : ∫ t in ψ..(θ - φ), rhoB θ φ ψ f t * w t = ∫ t in ψ..(θ - φ), Fa θ f t * w t :=
    integral_congr_Ioo D.hψ fun t ht => by rw [D.rhoB_III ht.1 ht.2.le]
  rw [e1, e2, e3, intervalIntegral.integral_add (D.intervalIntegrable_one_sub_rhoB_mul hw mφ mψ)
    (hFw.intervalIntegrable φ ψ)]
  ring

/-- `ρ_β`, as defined from `f` and `f'`, is integrable against continuous weights. -/
theorem intervalIntegrable_rhoBeta_mul {w : ℝ → ℝ} (hw : Continuous w) :
    IntervalIntegrable (fun t => rhoBeta θ f f' t * w t) volume 0 θ := by
  have hg := intervalIntegrable_f'_sub D.hi
  have hc : Continuous fun r => (f r + cos θ * f (θ - r)) / sin θ * w r := by
    have := D.hf; fun_prop
  have := (hg.neg.mul_continuousOn hw.continuousOn).add (hc.intervalIntegrable 0 θ)
  refine this.congr fun r _ => ?_
  simp only [rhoBeta, Pi.neg_apply]
  ring

/-- `∫_0^θ ρ_β w = ∫_0^θ (table) w`: the two agree off a countable set. -/
theorem integral_rhoBeta_mul (w : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * w t = ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * w t := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le D.hθ.le]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (D.breaks_countable.measure_zero volume),
    ae_ne_real θ] with x hxB hxθ hx
  rw [D.hrho x ⟨⟨hx.1, lt_of_le_of_ne hx.2 hxθ⟩, hxB⟩]

theorem integral_rhoB_tail {w : ℝ → ℝ} : ∫ t in (θ - φ)..θ, rhoB θ φ ψ f t * w t = 0 := by
  rw [integral_congr_Ioo (by linarith [D.hφ]) (k := fun _ => 0)
    fun t ht => by rw [D.rhoB_V ht.1, zero_mul]]
  simp

/-- `E_D' = (1 - ρ_β) u_t` off the breaks (Lemma 13.2.4(c) and the table). -/
theorem hasDerivAt_ED1 {r : ℝ} (hr : r ∈ Ioo 0 θ \ (S ∪ (fun r => θ - r) '' S)) :
    HasDerivAt (ED1 θ f) ((1 - rhoB θ φ ψ f r) * cos r) r := by
  obtain ⟨hfa, hgb⟩ := hasDerivAt_pair D.hd hr
  have h := ((lemma_13_2_4_c D.hs D.hf).2.2 hfa hgb).2.2.1
  rw [← D.hrho r hr]
  exact h

/-- `c_β' = ρ_β v_β` off the breaks (Lemma 13.2.4(a)). -/
theorem hasDerivAt_Cb1 {r : ℝ} (hr : r ∈ Ioo 0 θ \ (S ∪ (fun r => θ - r) '' S)) :
    HasDerivAt (Cb1 θ f) (rhoBeta θ f f' r * -cos r) r := by
  obtain ⟨hfa, hgb⟩ := hasDerivAt_pair D.hd hr
  exact (lemma_13_2_4_a D.hs D.hf hfa hgb).2.2.1

/-- Reflection: `∫_{θ/2}^{θ-φ} (k t + k(θ - t)) = ∫_φ^{θ-φ} k`. -/
theorem sym_sum {k : ℝ → ℝ} (hk : Continuous k) :
    ∫ t in (θ / 2)..(θ - φ), (k t + k (θ - t)) = ∫ t in φ..(θ - φ), k t := by
  have hk' : Continuous fun t => k (θ - t) := hk.comp (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_add (hk.intervalIntegrable _ _) (hk'.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left (fun t => k t) θ, sub_sub_cancel,
    show θ - θ / 2 = θ / 2 by ring, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hk.intervalIntegrable _ _)
      (hk.intervalIntegrable _ _)]

/-- **Lemma 13.3.2 (Half-width)**, first claim: `ℓ = x₀ - E_D(0)₁`. -/
theorem ell_eq :
    (∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t) = Q1 θ f (θ / 2) - ED1 θ f 0 := by
  have hF := continuous_Fa (θ := θ) D.hf
  have hG := continuous_Ga (θ := θ) D.hf
  have m0 : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, D.hθ.le⟩
  have mψ : ψ ∈ Icc 0 θ := ⟨D.hφ.le.trans D.hφψ.le, D.hψ.trans (by linarith [D.hφ])⟩
  have mχ : θ - φ ∈ Icc 0 θ := ⟨by linarith [D.hφθ, D.hφ], by linarith [D.hφ]⟩
  have hE := integral_eq_sub_off (F := ED1 θ f) (F' := fun t => (1 - rhoB θ φ ψ f t) * cos t)
    D.breaks_countable mψ.1 (continuous_ED1 D.hf).continuousOn
    (fun x hx hB => D.hasDerivAt_ED1 ⟨⟨hx.1, hx.2.trans_le mψ.2⟩, hB⟩)
    (D.intervalIntegrable_one_sub_rhoB_mul continuous_cos m0 mψ)
  have hQ := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Q1 θ f)
    (f' := fun t => -(Ga θ f t * cos (θ - t)) - Fa θ f t * cos t)
    (fun x _ => hasDerivAt_Q1 D.hs D.hf x)
    ((by fun_prop : Continuous fun t => -(Ga θ f t * cos (θ - t)) - Fa θ f t * cos t
      ).intervalIntegrable (θ / 2) (θ - φ))
  have hj : Continuous fun t => Fa θ f t * cos t := by fun_prop
  have hsy := D.sym_sum hj
  have e : ∫ t in (θ / 2)..(θ - φ), (-(Ga θ f t * cos (θ - t)) - Fa θ f t * cos t) =
      -∫ t in (θ / 2)..(θ - φ), (Fa θ f t * cos t + Fa θ f (θ - t) * cos (θ - t)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ => by rw [Ga_eq]; ring
  rw [e, hsy] at hQ
  have hb := D.balance continuous_cos
  rw [D.integral_rhoBeta_mul, ← intervalIntegral.integral_add_adjacent_intervals (b := θ - φ)
      (D.intervalIntegrable_rhoB_mul' continuous_cos m0 mχ)
      (D.intervalIntegrable_rhoB_mul' continuous_cos mχ ⟨D.hθ.le, le_rfl⟩),
    D.integral_rhoB_tail, add_zero]
  rw [← D.junction1] at hQ
  linarith

/-- `c_β(θ)₁ = c_β(0)₁ - ℓ` (Lemma 13.2.4(a) integrated). -/
theorem Cb1_self_sub :
    Cb1 θ f θ = Cb1 θ f 0 - ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t := by
  have h := integral_eq_sub_off (F := Cb1 θ f) (F' := fun t => rhoBeta θ f f' t * -cos t)
    D.breaks_countable D.hθ.le (continuous_Cb1 D.hf).continuousOn
    (fun x hx hB => D.hasDerivAt_Cb1 ⟨hx, hB⟩)
    ((D.intervalIntegrable_rhoBeta_mul continuous_cos).neg.congr fun t _ => by
      simp only [Pi.neg_apply]; ring)
  have e : ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * -cos t =
      -∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [e] at h
  linarith

/-- **Lemma 13.3.2 (Half-width)** for a balanced datum.  With `x₀ = q₁(θ/2)` and
`ℓ = ∫_0^θ ρ_β cos t dt`: `ℓ = x₀ - E_D(0)₁`, and `c_β(0) = (x₀ - ℓ, 1)`,
`c_α(θ) = (x₀ + ℓ, 1)`, `c_β(θ) = (x₀ - 2ℓ, 0)`, `c_α(0) = (x₀ + 2ℓ, 0)`,
`E_D(0) = (x₀ - ℓ, 0)`, `E_B(θ) = (x₀ + ℓ, 0)`. -/
theorem lemma_13_3_2 :
    let x₀ := Q1 θ f (θ / 2)
    let ℓ := ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t
    ℓ = x₀ - ED1 θ f 0 ∧
    (Cb1 θ f 0 = x₀ - ℓ ∧ Cb2 θ f 0 = 1) ∧
    (Ca1 θ f θ = x₀ + ℓ ∧ Ca2 θ f θ = 1) ∧
    (Cb1 θ f θ = x₀ - 2 * ℓ ∧ Cb2 θ f θ = 0) ∧
    (Ca1 θ f 0 = x₀ + 2 * ℓ ∧ Ca2 θ f 0 = 0) ∧
    (ED1 θ f 0 = x₀ - ℓ ∧ ED2 θ f 0 = 0) ∧
    (EB1 θ f θ = x₀ + ℓ ∧ EB2 θ f θ = 0) := by
  intro x₀ ℓ
  have hl : ℓ = x₀ - ED1 θ f 0 := D.ell_eq
  obtain ⟨-, -, -, hCb2, -, hED2, -⟩ := lemma_13_2_4_d D.hs D.hf D.hf0
  obtain ⟨-, -, -, hsC, hsE, -⟩ := lemma_13_2_4_e D.hs D.hf
  have hCE : Cb1 θ f 0 = ED1 θ f 0 := by simp [ED1]
  have hCbθ : Cb2 θ f θ = 0 := by
    rw [Cb2, Y2_self D.hf, sub_self, D.hf0]
    field_simp [D.hs]
    ring
  have hCb1θ : Cb1 θ f θ = x₀ - 2 * ℓ := by
    rw [D.Cb1_self_sub, hCE]
    show ED1 θ f 0 - ℓ = x₀ - 2 * ℓ
    linarith
  have h0 := hsC 0
  have hθ' := hsC θ
  have hE0 := hsE 0
  rw [sub_zero] at h0 hE0
  rw [sub_self] at hθ'
  refine ⟨hl, ⟨by rw [hCE]; linarith, hCb2⟩, ⟨?_, ?_⟩, ⟨hCb1θ, hCbθ⟩, ⟨?_, ?_⟩,
    ⟨by linarith, hED2⟩, ⟨?_, ?_⟩⟩
  · rw [← h0.1, hCE]; linarith
  · rw [← h0.2, hCb2]
  · rw [← hθ'.1, hCb1θ]; ring
  · rw [← hθ'.2, hCbθ]
  · rw [← hE0.1]; linarith
  · rw [← hE0.2, hED2]

end BalancedDatum

end Ch13

end AngledSofa
