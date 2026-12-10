import SofaProof.Paper.Ch14_L1414
import SofaProof.Teardrop.Main
import SofaProof.Obtuse.PatternII.Frame
import SofaProof.Paper.Ch19_C1976

/-!
# Theorem 14.1.3 (the teardrop)

**Theorem 14.1.3.** For every `θ ∈ [π/2, π)`, `T_θ` is a convex moving sofa for the hallway
turning by `θ` (pattern II), with area `T(θ)` given by
`s T(θ) = (1 + 2a)/4 + γ s / b + 3a² / (2 b n)`, `a = −c`, `b = 2 − a`, `n = b + σ̂ cot X` (14.1).
In particular `µ(θ) ≥ T(θ)` and `T(π/2) = (1 + π)/4`. As `θ → π`,
`(π − θ) T(θ) → T∞ = (3√3 cos X₀ + 9 sin X₀) / (4(√3 cos X₀ + sin X₀)) = 1.35653…`,
`X₀ = √3/2`.

The teardrop `T_θ` is the specification's `teardrop θ` (Definition 14.1.2), placed in the
hallway as `placedTeardrop θ = T_θ + (0, 1/2)`; its area `T(θ)` is `Tarea θ`; `µ(θ)` is
`sofaConstant θ`; "pattern II" is membership in `S_II = Obtuse.classII θ` (Definition 3.1.2)
together with a motion of net rotation `θ − π` (Lemma 14.1.1;
`Obtuse.PatternI.HasNetRotation`).

Most parts were proved earlier and are assembled here:

* convexity: `AngledSofa.convex_teardrop`;
* moving sofa: `Teardrop.isMovingSofa_placedTeardrop` (`Teardrop/Moves.lean`);
* pattern II: `Obtuse.placedTeardrop_mem_classII` (`Obtuse/PatternII/Frame.lean`);
* area: `Teardrop.obtuseBounds_tearArea'` (`Teardrop/Main.lean`), (14.1):
  `Teardrop.Angle.sin_mul_Tarea` (`Teardrop/AreaFormula.lean`);
* `T(π/2) = (1 + π)/4`: `AngledSofa.Tarea_pi_div_two` (`SofaStatement/TestsObtuse.lean`).

New here: the net rotation `θ − π` of the teardrop's motion (`hasNetRotation_teardrop`),
`µ(θ) ≥ T(θ)` (`Tarea_le_sofaConstant`), the asymptotic `(π − θ) T(θ) → T∞`
(`tendsto_gamma_mul_Tarea`) and the decimal value `1.35653 ≤ T∞ < 1.35654` (`Tinf_bounds`),
which uses Taylor bounds for `sin` and `cos` (`sin_ge_7`, `cos_le_8`, `sin_le_9`, `cos_ge_10`)
and `1.7320508 < √3 < 1.7320509`.
-/

noncomputable section

namespace AngledSofa.Paper.T1413

open Real Set Filter Topology MeasureTheory Teardrop
open scoped unitInterval

/-! ## Taylor bounds for `sin` and `cos` on `[0, ∞)` -/

/-- If `f(0) = 0` and `f' ≥ 0` on `[0, ∞)`, then `f ≥ 0` on `[0, ∞)`. -/
theorem nonneg_of_deriv {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (h0 : f 0 = 0)
    (hd : ∀ y, 0 ≤ y → 0 ≤ f' y) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have := le_of_hasDerivAt_nonneg hx (fun y _ => hf y) (fun y hy => hd y hy.1)
  rwa [h0] at this

theorem cos_le_4 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have := nonneg_of_deriv (f := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y)
    (f' := fun y => -y + y ^ 3 / 6 + sin y)
    (fun y => by
      have := (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 4 y).div_const 24)).sub (hasDerivAt_cos y)
      refine this.congr_deriv ?_
      push_cast; ring)
    (by simp) (fun y hy => by have := sin_ge_sub_cube hy; linarith) hx
  linarith

theorem sin_le_5 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have := nonneg_of_deriv (f := fun y => y - y ^ 3 / 6 + y ^ 5 / 120 - sin y)
    (f' := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y)
    (fun y => by
      have := (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120)).sub (hasDerivAt_sin y)
      refine this.congr_deriv ?_
      push_cast; ring)
    (by simp) (fun y hy => by have := cos_le_4 hy; linarith) hx
  linarith

theorem cos_ge_6 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have := nonneg_of_deriv (f := fun y => cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
    (f' := fun y => y - y ^ 3 / 6 + y ^ 5 / 120 - sin y)
    (fun y => by
      have := (hasDerivAt_cos y).sub ((((hasDerivAt_const y (1 : ℝ)).sub
        ((hasDerivAt_pow 2 y).div_const 2)).add ((hasDerivAt_pow 4 y).div_const 24)).sub
        ((hasDerivAt_pow 6 y).div_const 720))
      refine this.congr_deriv ?_
      push_cast; ring)
    (by simp) (fun y hy => by have := sin_le_5 hy; linarith) hx
  linarith

theorem sin_ge_7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have := nonneg_of_deriv
    (f := fun y => sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040))
    (f' := fun y => cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
    (fun y => by
      have := (hasDerivAt_sin y).sub ((((hasDerivAt_id y).sub
        ((hasDerivAt_pow 3 y).div_const 6)).add ((hasDerivAt_pow 5 y).div_const 120)).sub
        ((hasDerivAt_pow 7 y).div_const 5040))
      refine this.congr_deriv ?_
      push_cast; ring)
    (by simp) (fun y hy => by have := cos_ge_6 hy; linarith) hx
  linarith

theorem cos_le_8 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have := nonneg_of_deriv
    (f := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - cos y)
    (f' := fun y => -(y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040) + sin y)
    (fun y => by
      have := (((((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 6 y).div_const 720)).add
        ((hasDerivAt_pow 8 y).div_const 40320)).sub (hasDerivAt_cos y)
      refine this.congr_deriv ?_
      push_cast; ring)
    (by simp) (fun y hy => by have := sin_ge_7 hy; linarith) hx
  linarith

theorem sin_le_9 {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have := nonneg_of_deriv
    (f := fun y => y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 - sin y)
    (f' := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - cos y)
    (fun y => by
      have := (((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120)).sub ((hasDerivAt_pow 7 y).div_const 5040)).add
        ((hasDerivAt_pow 9 y).div_const 362880)).sub (hasDerivAt_sin y)
      refine this.congr_deriv ?_
      push_cast; ring)
    (by simp) (fun y hy => by have := cos_le_8 hy; linarith) hx
  linarith

theorem cos_ge_10 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ cos x := by
  have := nonneg_of_deriv
    (f := fun y => cos y -
      (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - y ^ 10 / 3628800))
    (f' := fun y => y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 - sin y)
    (fun y => by
      have := (hasDerivAt_cos y).sub ((((((hasDerivAt_const y (1 : ℝ)).sub
        ((hasDerivAt_pow 2 y).div_const 2)).add ((hasDerivAt_pow 4 y).div_const 24)).sub
        ((hasDerivAt_pow 6 y).div_const 720)).add ((hasDerivAt_pow 8 y).div_const 40320)).sub
        ((hasDerivAt_pow 10 y).div_const 3628800))
      refine this.congr_deriv ?_
      push_cast; ring)
    (by simp) (fun y hy => by have := sin_le_9 hy; linarith) hx
  linarith

/-! ## The constant `T∞` -/

/-- `X₀ = √3/2`, the limit of `X` as `γ → 0` (Lemma 14.1.4). -/
def X0 : ℝ := √3 / 2

/-- `T∞ = (3√3 cos X₀ + 9 sin X₀) / (4(√3 cos X₀ + sin X₀))` (Theorem 14.1.3). -/
def Tinf : ℝ := (3 * √3 * cos X0 + 9 * sin X0) / (4 * (√3 * cos X0 + sin X0))

theorem sqrt_three_bounds : (1.7320508 : ℝ) < √3 ∧ √3 < 1.7320509 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **Theorem 14.1.3, the decimal value**: `T∞ = 1.35653…`, i.e. `1.35653 ≤ T∞ < 1.35654`. -/
theorem Tinf_bounds : (1.35653 : ℝ) ≤ Tinf ∧ Tinf < 1.35654 := by
  obtain ⟨r1, r2⟩ := sqrt_three_bounds
  set r := √3 with hr
  obtain ⟨xl, hxl_def⟩ : ∃ x : ℝ, x = 0.8660254 := ⟨_, rfl⟩
  obtain ⟨xh, hxh_def⟩ : ∃ x : ℝ, x = 0.86602545 := ⟨_, rfl⟩
  have hxl : xl ≤ X0 := by rw [X0, ← hr, hxl_def]; linarith
  have hxh : X0 ≤ xh := by rw [X0, ← hr, hxh_def]; linarith
  have hxl0 : (0 : ℝ) ≤ xl := by rw [hxl_def]; norm_num
  have hxh1 : xh ≤ π / 2 := by rw [hxh_def]; linarith [pi_gt_three]
  have hX0 : 0 ≤ X0 := hxl0.trans hxl
  -- `sin` increases and `cos` decreases on `[0, π/2]`.
  have hs1 : sin xl ≤ sin X0 :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (hxh.trans hxh1) hxl
  have hs2 : sin X0 ≤ sin xh :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hxh1 hxh
  have hc1 : cos X0 ≤ cos xl :=
    cos_le_cos_of_nonneg_of_le_pi hxl0 (by linarith [pi_pos]) hxl
  have hc2 : cos xh ≤ cos X0 :=
    cos_le_cos_of_nonneg_of_le_pi hX0 (by linarith [pi_pos]) hxh
  have sl := sin_ge_7 hxl0
  have su := sin_le_9 (hxl0.trans (hxl.trans hxh))
  have cu := cos_le_8 hxl0
  have cl := cos_ge_10 (hxl0.trans (hxl.trans hxh))
  have p1 : (0.7617592 : ℝ) ≤ xl - xl ^ 3 / 6 + xl ^ 5 / 120 - xl ^ 7 / 5040 := by
    rw [hxl_def]; norm_num
  have p2 : xh - xh ^ 3 / 6 + xh ^ 5 / 120 - xh ^ 7 / 5040 + xh ^ 9 / 362880 ≤ (0.7617601 : ℝ) := by
    rw [hxh_def]; norm_num
  have p3 : 1 - xl ^ 2 / 2 + xl ^ 4 / 24 - xl ^ 6 / 720 + xl ^ 8 / 40320 ≤ (0.6478595 : ℝ) := by
    rw [hxl_def]; norm_num
  have p4 : (0.6478593 : ℝ) ≤
      1 - xh ^ 2 / 2 + xh ^ 4 / 24 - xh ^ 6 / 720 + xh ^ 8 / 40320 - xh ^ 10 / 3628800 := by
    rw [hxh_def]; norm_num
  have hS : (0.7617592 : ℝ) ≤ sin X0 := by linarith
  have hS' : sin X0 ≤ (0.7617601 : ℝ) := by linarith
  have hC : cos X0 ≤ (0.6478595 : ℝ) := by linarith
  have hC' : (0.6478593 : ℝ) ≤ cos X0 := by linarith
  have hrc1 : r * cos X0 ≤ 1.7320509 * 0.6478595 :=
    mul_le_mul r2.le hC (by linarith) (by norm_num)
  have hrc2 : 1.7320508 * 0.6478593 ≤ r * cos X0 :=
    mul_le_mul r1.le hC' (by norm_num) (by linarith)
  have hD : 0 < 4 * (r * cos X0 + sin X0) := by nlinarith
  rw [Tinf, ← hr]
  constructor
  · rw [le_div_iff₀ hD]
    nlinarith
  · rw [div_lt_iff₀ hD]
    nlinarith

/-! ## The asymptotic `(π − θ) T(θ) → T∞` -/

theorem tendsto_gamma_div_sin : Tendsto (fun θ => (π - θ) / sin θ) (𝓝[<] π) (𝓝 1) := by
  have hmap : Tendsto (fun θ : ℝ => π - θ) (𝓝[<] π) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun θ : ℝ => π - θ) (𝓝 π) (𝓝 (π - π)) :=
        (continuous_const.sub continuous_id).tendsto π
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < π)
      exact sub_ne_zero.2 hθ.ne'
  have := (L1414.tendsto_sin_div_self.inv₀ one_ne_zero).comp hmap
  simp only [inv_one] at this
  refine this.congr (fun θ => ?_)
  simp [sin_pi_sub]

/-- **Theorem 14.1.3, the asymptotic**: `(π − θ) T(θ) → T∞` as `θ → π⁻`. -/
theorem tendsto_gamma_mul_Tarea :
    Tendsto (fun θ => (π - θ) * Tarea θ) (𝓝[<] π) (𝓝 Tinf) := by
  have hc : Tendsto (fun θ : ℝ => cos θ) (𝓝[<] π) (𝓝 (-1)) := by
    have := (continuous_cos.tendsto π).mono_left (nhdsWithin_le_nhds (s := Iio π))
    rwa [cos_pi] at this
  have hσ : Tendsto sigmaHat (𝓝[<] π) (𝓝 √3) := by
    have hcont : Continuous sigmaHat := by unfold sigmaHat; fun_prop
    have := (hcont.tendsto π).mono_left (nhdsWithin_le_nhds (s := Iio π))
    rw [sigmaHat, cos_pi] at this
    norm_num at this
    exact this
  have hX := L1414.tendsto_X_pi
  have hcX : Tendsto (fun θ => cos (X θ)) (𝓝[<] π) (𝓝 (cos X0)) :=
    (continuous_cos.tendsto _).comp hX
  have hsX : Tendsto (fun θ => sin (X θ)) (𝓝[<] π) (𝓝 (sin X0)) :=
    (continuous_sin.tendsto _).comp hX
  have hg : Tendsto (fun θ : ℝ => π - θ) (𝓝[<] π) (𝓝 0) := by
    have : Tendsto (fun θ : ℝ => π - θ) (𝓝 π) (𝓝 (π - π)) :=
      (continuous_const.sub continuous_id).tendsto π
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hgs := tendsto_gamma_div_sin
  -- `(π − θ) T = (π − θ)²/(2 + c) + ((π − θ)/s) · N / (4 (2 + c) D)`
  have heq : ∀ θ, (π - θ) * Tarea θ = (π - θ) ^ 2 / (2 + cos θ) +
      (π - θ) / sin θ *
        (((2 + cos θ) * (1 - 2 * cos θ) * sigmaHat θ * cos (X θ) +
          (4 - 4 * cos θ - cos θ ^ 2 - 2 * cos θ ^ 3) * sin (X θ)) /
        (4 * (2 + cos θ) * (sigmaHat θ * cos (X θ) + (2 + cos θ) * sin (X θ)))) := by
    intro θ
    rw [Tarea]
    generalize sigmaHat θ * cos (X θ) + (2 + cos θ) * sin (X θ) = D
    generalize (2 + cos θ) * (1 - 2 * cos θ) * sigmaHat θ * cos (X θ) +
      (4 - 4 * cos θ - cos θ ^ 2 - 2 * cos θ ^ 3) * sin (X θ) = N
    generalize 2 + cos θ = P
    ring
  have h2c : Tendsto (fun θ : ℝ => 2 + cos θ) (𝓝[<] π) (𝓝 (2 + -1)) := tendsto_const_nhds.add hc
  have hN : Tendsto (fun θ => (2 + cos θ) * (1 - 2 * cos θ) * sigmaHat θ * cos (X θ) +
      (4 - 4 * cos θ - cos θ ^ 2 - 2 * cos θ ^ 3) * sin (X θ)) (𝓝[<] π)
      (𝓝 ((2 + -1) * (1 - 2 * -1) * √3 * cos X0 +
        (4 - 4 * -1 - (-1) ^ 2 - 2 * (-1) ^ 3) * sin X0)) :=
    ((h2c.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hc))).mul hσ |>.mul hcX).add
      ((((tendsto_const_nhds.sub (tendsto_const_nhds.mul hc)).sub (hc.pow 2)).sub
        (tendsto_const_nhds.mul (hc.pow 3))).mul hsX)
  have hD0 : 0 < √3 * cos X0 + sin X0 := by
    have : 0 < cos X0 := cos_pos_of_mem_Ioo ⟨by
      have := Real.sqrt_nonneg 3; simp only [X0]; linarith [pi_pos], by
      simp only [X0]; nlinarith [sqrt_three_bounds.2, pi_gt_three]⟩
    have : 0 < sin X0 := sin_pos_of_pos_of_lt_pi (by simp only [X0]; positivity)
      (by simp only [X0]; nlinarith [sqrt_three_bounds.2, pi_gt_three])
    positivity
  have hD : Tendsto (fun θ => 4 * (2 + cos θ) * (sigmaHat θ * cos (X θ) +
      (2 + cos θ) * sin (X θ))) (𝓝[<] π)
      (𝓝 (4 * (2 + -1) * (√3 * cos X0 + (2 + -1) * sin X0))) :=
    (tendsto_const_nhds.mul h2c).mul ((hσ.mul hcX).add (h2c.mul hsX))
  have hDne : 4 * (2 + -1 : ℝ) * (√3 * cos X0 + (2 + -1) * sin X0) ≠ 0 := by
    norm_num; exact hD0.ne'
  have hall := ((hg.pow 2).div h2c (by norm_num)).add (hgs.mul (hN.div hD hDne))
  have hval : (0 : ℝ) ^ 2 / (2 + -1) + 1 * (((2 + -1) * (1 - 2 * -1) * √3 * cos X0 +
      (4 - 4 * -1 - (-1) ^ 2 - 2 * (-1) ^ 3) * sin X0) /
      (4 * (2 + -1) * (√3 * cos X0 + (2 + -1) * sin X0))) = Tinf := by
    rw [Tinf]; ring
  rw [hval] at hall
  exact hall.congr (fun θ => (heq θ).symm)

/-! ## The net rotation of the teardrop's motion -/

/-- The motion `Teardrop.motion` of the placed teardrop has net rotation `θ − π`
(Lemma 14.1.1 for the teardrop). -/
theorem hasNetRotation_teardrop {θ : ℝ} (h0 : π / 2 ≤ θ) (h1 : θ < π) :
    Obtuse.PatternI.HasNetRotation θ (placedTeardrop θ) (Teardrop.motion θ) (θ - π) := by
  refine ⟨isMovingSofa_placedTeardrop h0 h1, fun τ => π - θ - Tm θ τ, ?_, ?_, ?_, ?_⟩
  · unfold Tm; fun_prop
  · show π - θ - Tm θ ((0 : I) : ℝ) = 0
    simp [Tm]
  · intro τ p
    simp only [Teardrop.motion, rotateTranslate_apply, zero_add, map_add, Sofa.rot_eq_rotation]
  · show -(π - θ - Tm θ ((1 : I) : ℝ)) = θ - π
    simp [Tm]

/-- `µ(θ) ≥ T(θ)` (Theorem 14.1.3). -/
theorem Tarea_le_sofaConstant {θ : ℝ} (h0 : π / 2 ≤ θ) (h1 : θ < π) :
    ENNReal.ofReal (Tarea θ) ≤ sofaConstant θ := by
  have hv : volume (placedTeardrop θ) = ENNReal.ofReal (Tarea θ) := by
    unfold placedTeardrop
    rw [volume_translate]
    exact obtuseBounds_tearArea' θ h0 h1
  rw [← hv]
  exact le_iSup₂ (f := fun (s : Set ℝ²) (_ : ∃ m, IsMovingSofa θ s m) => volume s)
    (placedTeardrop θ) ⟨_, isMovingSofa_placedTeardrop h0 h1⟩

/-- **Theorem 14.1.3**, in full. For every `θ ∈ [π/2, π)`:

* `T_θ` is convex, and its translate `T_θ + (0, 1/2)` is a moving sofa for the hallway turning
  by `θ`, of pattern II: it lies in `S_II`, and its motion has net rotation `θ − π`;
* its area is `T(θ)` (`volume (teardrop θ) = T(θ)`), and (14.1) holds:
  `s T(θ) = (1 + 2a)/4 + γ s / b + 3a²/(2 b n)` with `a = −c`, `b = 2 − a`,
  `n = b + σ̂ cot X`;
* `µ(θ) ≥ T(θ)`;

and `T(π/2) = (1 + π)/4`, `(π − θ) T(θ) → T∞` as `θ → π⁻`, and `T∞ = 1.35653…`. -/
theorem theorem_14_1_3 :
    (∀ θ : ℝ, π / 2 ≤ θ → θ < π →
      Convex ℝ (teardrop θ) ∧
      Obtuse.PatternI.HasNetRotation θ (placedTeardrop θ) (Teardrop.motion θ) (θ - π) ∧
      placedTeardrop θ ∈ Obtuse.classII θ ∧
      volume (teardrop θ) = ENNReal.ofReal (Tarea θ) ∧
      sin θ * Tarea θ = (1 + 2 * -cos θ) / 4 + (π - θ) * sin θ / (2 - -cos θ) +
        3 * (-cos θ) ^ 2 /
          (2 * (2 - -cos θ) * (2 - -cos θ + sigmaHat θ * (cos (X θ) / sin (X θ)))) ∧
      ENNReal.ofReal (Tarea θ) ≤ sofaConstant θ) ∧
    Tarea (π / 2) = (1 + π) / 4 ∧
    Tendsto (fun θ => (π - θ) * Tarea θ) (𝓝[<] π)
      (𝓝 ((3 * √3 * cos (√3 / 2) + 9 * sin (√3 / 2)) /
        (4 * (√3 * cos (√3 / 2) + sin (√3 / 2))))) ∧
    (1.35653 : ℝ) ≤ (3 * √3 * cos (√3 / 2) + 9 * sin (√3 / 2)) /
        (4 * (√3 * cos (√3 / 2) + sin (√3 / 2))) ∧
    (3 * √3 * cos (√3 / 2) + 9 * sin (√3 / 2)) /
        (4 * (√3 * cos (√3 / 2) + sin (√3 / 2))) < 1.35654 :=
  ⟨fun θ h0 h1 => ⟨convex_teardrop θ, hasNetRotation_teardrop h0 h1,
    Obtuse.placedTeardrop_mem_classII h0 h1, obtuseBounds_tearArea' θ h0 h1,
    Angle.sin_mul_Tarea ⟨h0, h1⟩, Tarea_le_sofaConstant h0 h1⟩,
    Tarea_pi_div_two, tendsto_gamma_mul_Tarea, Tinf_bounds.1, Tinf_bounds.2⟩

end AngledSofa.Paper.T1413
