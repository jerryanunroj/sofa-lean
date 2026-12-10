import SofaProof.AcuteMono.CoreGreen
import SofaProof.AcuteMono.GreenPrim

/-!
# Green's formula on the pieces of the cap and of the `B`-tail

On each piece between two consecutive breakpoints, the density `ρ_α` is `p + q G` for
constants `p, q` (Theorem 10.4.1). The weight of the cap term is `∂_t c_{α,2} = ρ_α sin (θ - t)`,
and the weight of the `B`-tail term is `∂_t E_{B,1} = (1 - ρ_α) cos (θ - t)`. On a piece, both are
uniformly Lipschitz in `θ`, through `G = (g - τ) / s`. `hasDerivAt_greenPrim` then gives the
variation of each piece (`capPiece`, `bPiece`). The armature variations cancel in the bulk term,
which becomes `∫ (p + q G) (Ẏ·u_α - f)`.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa
open scoped NNReal Interval

theorem ULip.trig_sub {s K : Set ℝ} {k : ℝ → ℝ} (hk : LipschitzWith 1 k)
    (hb : ∀ x, |k x| ≤ 1) : ULip s K fun θ x => k (θ - x) := by
  refine ⟨1, 1, fun x _ => ⟨?_, fun θ _ => hb _⟩⟩
  have : LipschitzWith 1 (fun θ => k (θ - x)) := LipschitzWith.of_dist_le_mul fun θ θ' => by
    have := hk.dist_le_mul (θ - x) (θ' - x)
    simpa [Real.dist_eq] using this
  exact this.lipschitzOnWith

theorem not_breaks_of_not_brk {θ₀ t : ℝ} (ht : t ∉ brk θ₀) :
    t ∉ breaks θ₀ (fivePhaseConstants θ₀).1 (fivePhaseConstants θ₀).2.1 := by
  simp only [brk, breaks, mem_insert_iff, mem_singleton_iff, not_or] at ht ⊢
  exact ⟨ht.1, ht.2.2.1, ht.2.2.2⟩

/-- The variation of `G(θ, t)` at fixed time. -/
def GaD (θ₀ t : ℝ) : ℝ :=
  (armDR θ₀ t - 1 / cos (θ₀ / 2) ^ 2 / 2) * (sin θ₀)⁻¹ +
    (arm5 θ₀ (θ₀ - t) - tan (θ₀ / 2)) * (-cos θ₀ / sin θ₀ ^ 2)

/-- The variation of `c_{α,1}` at fixed time. -/
def Ca1d (θ₀ : ℝ) (Y₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Y₁ t + armD θ₀ t * cos (θ₀ - t) + arm5 θ₀ t * -sin (θ₀ - t)

/-- The variation of `c_{α,2}` at fixed time. -/
def Ca2d (θ₀ : ℝ) (Y₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Y₂ t - (armD θ₀ t * sin (θ₀ - t) + arm5 θ₀ t * cos (θ₀ - t))

section

variable (pa : AcuteParameters)
include pa

theorem hasDerivAt_Ga_fixed {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {t : ℝ}
    (ht : t ∉ brk θ₀) :
    HasDerivAt (fun θ => Ga θ (arm5 θ) t) (GaD θ₀ t) θ₀ ∧ ContinuousAt (GaD θ₀) t := by
  have S := setup_of pa h₀ h₁
  obtain ⟨hs0, -, hc20⟩ := trig_ne S.h0 S.h1
  obtain ⟨-, -, -, d, e, f⟩ := not_brk ht
  have hR := hasDerivAt_arm5_refl pa h₀ h₁ d e f
  have htan : HasDerivAt (fun θ => tan (θ / 2)) (1 / cos (θ₀ / 2) ^ 2 / 2) θ₀ := by
    have := (hasDerivAt_tan hc20).comp θ₀ ((hasDerivAt_id θ₀).div_const 2)
    exact this.congr_deriv (by simp; ring)
  have hinv : HasDerivAt (fun θ => (sin θ)⁻¹) (-cos θ₀ / sin θ₀ ^ 2) θ₀ :=
    (hasDerivAt_sin θ₀).inv hs0
  refine ⟨((hR.sub htan).mul hinv).congr_of_eventuallyEq
    (Eventually.of_forall fun θ => by simp only [Ga, Pi.sub_apply, Pi.mul_apply, div_eq_mul_inv]), ?_⟩
  have hc := continuousAt_armDR pa h₀ h₁ d e f
  have hf : Continuous (arm5 θ₀) := S.continuous_arm
  unfold GaD
  exact ((hc.sub continuousAt_const).mul continuousAt_const).add
    (((hf.comp (continuous_sub_left θ₀)).continuousAt.sub continuousAt_const).mul
      continuousAt_const)

theorem continuousAt_Ga_joint {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) (t₀ : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => Ga z.1 (arm5 z.1) z.2) (θ₀, t₀) := by
  have S := setup_of pa h₀ h₁
  obtain ⟨hs0, -, -⟩ := trig_ne S.h0 S.h1
  have hR : ContinuousAt (fun z : ℝ × ℝ => arm5 z.1 (z.1 - z.2)) (θ₀, t₀) := by
    have := continuousAt_arm5 pa (x₁ := θ₀ - t₀) h₀ h₁
    exact ContinuousAt.comp (g := fun q : ℝ × ℝ => arm5 q.1 q.2)
      (f := fun z : ℝ × ℝ => (z.1, z.1 - z.2)) this (by fun_prop)
  have ht := continuousAt_tan_half_fst pa h₀ h₁ t₀
  simp only [Ga]
  exact (hR.sub ht).div (continuous_sin.comp continuous_fst).continuousAt hs0

theorem hasDerivAt_Ca_fixed {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {Y₁ Y₂ : ℝ → ℝ}
    (hY : IsCornerVariation θ₀ Y₁ Y₂) {t : ℝ} (htI : t ∈ Icc 0 θ₀) (ht : t ∉ brk θ₀) :
    HasDerivAt (fun θ => Ca1 θ (arm5 θ) t) (Ca1d θ₀ Y₁ t) θ₀ ∧
      HasDerivAt (fun θ => Ca2 θ (arm5 θ) t) (Ca2d θ₀ Y₂ t) θ₀ := by
  obtain ⟨a, b, c, -, -, -⟩ := not_brk ht
  have hA := hasDerivAt_arm5 pa h₀ h₁ a b c
  have hcos : HasDerivAt (fun θ => cos (θ - t)) (-sin (θ₀ - t)) θ₀ :=
    ((hasDerivAt_id' θ₀).sub_const t).cos.congr_deriv (by simp)
  have hsin : HasDerivAt (fun θ => sin (θ - t)) (cos (θ₀ - t)) θ₀ :=
    ((hasDerivAt_id' θ₀).sub_const t).sin.congr_deriv (by simp)
  have e1 := (hasDerivAt_along_const (hY.2.2.1 t htI)).add (hA.mul hcos)
  have e2 := (hasDerivAt_along_const (hY.2.2.2 t htI)).sub (hA.mul hsin)
  exact ⟨e1.congr_deriv (by unfold Ca1d armD; ring), e2.congr_deriv (by unfold Ca2d armD; ring)⟩

theorem continuousAt_Ca_joint {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {Y₁ Y₂ : ℝ → ℝ}
    (hY : IsCornerVariation θ₀ Y₁ Y₂) {t : ℝ} (htI : t ∈ Icc 0 θ₀) :
    ContinuousAt (fun z : ℝ × ℝ => Ca1 z.1 (arm5 z.1) z.2) (θ₀, t) ∧
      ContinuousAt (fun z : ℝ × ℝ => Ca2 z.1 (arm5 z.1) z.2) (θ₀, t) := by
  have hA := continuousAt_arm5 pa (x₁ := t) h₀ h₁
  have h1 := (hY.2.2.1 t htI).continuousAt
  have h2 := (hY.2.2.2 t htI).continuousAt
  exact ⟨h1.add (hA.mul (by fun_prop)), h2.sub (hA.mul (by fun_prop))⟩

/-- **Green's formula on a piece of the cap.** -/
theorem capPiece {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {Y₁ Y₂ : ℝ → ℝ}
    (hY : IsCornerVariation θ₀ Y₁ Y₂) {a b : ℝ → ℝ} {a' b' p q : ℝ}
    (ha : HasDerivAt a a' θ₀) (hb : HasDerivAt b b' θ₀) (hab : a θ₀ < b θ₀)
    (ha0 : 0 ≤ a θ₀) (hb0 : b θ₀ ≤ θ₀)
    (hρ : ∀ᶠ θ in 𝓝 θ₀, ∀ t ∈ Ioo (a θ) (b θ),
      rhoA θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1 (fivePhaseConstants θ).2.2 t =
        p + q * Ga θ (arm5 θ) t) :
    HasDerivAt (fun θ => ∫ t in a θ..b θ,
        Ca1 θ (arm5 θ) t * ((p + q * Ga θ (arm5 θ) t) * sin (θ - t)))
      ((∫ t in a θ₀..b θ₀, (p + q * Ga θ₀ (arm5 θ₀) t) * (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t)) +
        Ca1 θ₀ (arm5 θ₀) (b θ₀) * deriv (fun θ => Ca2 θ (arm5 θ) (b θ)) θ₀ -
        Ca1 θ₀ (arm5 θ₀) (a θ₀) * deriv (fun θ => Ca2 θ (arm5 θ) (a θ)) θ₀) θ₀ := by
  have S := setup_of pa h₀ h₁
  have hf0 : Continuous (arm5 θ₀) := S.continuous_arm
  obtain ⟨ε, hε, hsU, hU1, hU2, hUt, hUi, hUa, hUr⟩ := family_ctx pa h₀ h₁
  obtain ⟨hUY1, -⟩ := ulip_Y pa hsU hU1 hU2 hUt hUi S.h0.le
  have hsn : Metric.ball θ₀ ε ∈ 𝓝 θ₀ := Metric.ball_mem_nhds θ₀ hε
  have hK : Icc (a θ₀) (b θ₀) ⊆ KK θ₀ := Icc_subset_Icc (by linarith) (by linarith)
  have hI : Icc (a θ₀) (b θ₀) ⊆ Icc 0 θ₀ := Icc_subset_Icc ha0 hb0
  have hUG : ULip (Metric.ball θ₀ ε) (KK θ₀) fun θ t => Ga θ (arm5 θ) t :=
    ((hUr.sub hUt).mul hUi).congr fun θ _ t _ => by simp only [Ga, div_eq_mul_inv]
  have hUX : ULip (Metric.ball θ₀ ε) (KK θ₀) fun θ t => Ca1 θ (arm5 θ) t :=
    (hUY1.add (hUa.mul (ULip.trig_sub lipschitzWith_cos abs_cos_le_one))).congr
      fun _ _ _ _ => rfl
  have hUW : ULip (Metric.ball θ₀ ε) (KK θ₀)
      fun θ t => (p + q * Ga θ (arm5 θ) t) * sin (θ - t) :=
    ((ULip.const p).add ((ULip.const q).mul hUG)).mul
      (ULip.trig_sub lipschitzWith_sin abs_sin_le_one)
  have hcont : ∀ θ ∈ Metric.ball θ₀ ε, Continuous (arm5 θ) := fun θ hθ =>
    continuous_arm5 pa (hsU hθ).1 (hsU hθ).2
  have hρ0 := hρ.self_of_nhds
  have hG0 : Continuous fun t => Ga θ₀ (arm5 θ₀) t := continuous_Ga hf0
  refine (hasDerivAt_greenPrim (X := fun θ t => Ca1 θ (arm5 θ) t)
    (W := fun θ t => (p + q * Ga θ (arm5 θ) t) * sin (θ - t))
    (E := fun θ t => Ca2 θ (arm5 θ) t) (Xd := Ca1d θ₀ Y₁)
    (Wd := fun t => q * GaD θ₀ t * sin (θ₀ - t) + (p + q * Ga θ₀ (arm5 θ₀) t) * cos (θ₀ - t))
    (Xt := fun t => -((p + q * Ga θ₀ (arm5 θ₀) t) * cos (θ₀ - t))) (Ed := Ca2d θ₀ Y₂)
    (S := brk θ₀) hab ha hb hsn (hUX.mono subset_rfl hK) (hUW.mono subset_rfl hK)
    (fun θ hθ => continuous_Ca1 (hcont θ hθ)) (fun θ hθ => ?_)
    (fun t ht => (continuousAt_Ca_joint pa h₀ h₁ hY (hI ht)).1) (fun t _ => ?_)
    (brk_countable θ₀) (fun t ht htS => (hasDerivAt_Ca_fixed pa h₀ h₁ hY (hI ht) htS).1)
    (fun t _ htS => ?_) (fun t _ htS => ?_) (fun t ht htS => ?_) ?_ ?_
    (fun t ht htS => (hasDerivAt_Ca_fixed pa h₀ h₁ hY
      (hI (Ioo_subset_Icc_self ht)) htS).2)).congr_deriv ?_
  · have := continuous_Ga (θ := θ) (hcont θ hθ)
    fun_prop
  · exact (continuousAt_const.add (continuousAt_const.mul (continuousAt_Ga_joint pa h₀ h₁ t))).mul
      (by fun_prop)
  · have hG := (hasDerivAt_Ga_fixed pa h₀ h₁ htS).1
    have hsin : HasDerivAt (fun θ => sin (θ - t)) (cos (θ₀ - t)) θ₀ :=
      ((hasDerivAt_id' θ₀).sub_const t).sin.congr_deriv (by simp)
    exact (((hG.const_mul q).const_add p).mul hsin).congr_deriv (by ring)
  · have hc := (hasDerivAt_Ga_fixed pa h₀ h₁ htS).2
    exact ((continuousAt_const.mul hc).mul (by fun_prop)).add
      ((continuousAt_const.add (continuousAt_const.mul hG0.continuousAt)).mul (by fun_prop))
  · exact (S.hasDerivAt_Ca1 (not_breaks_of_not_brk htS)).congr_deriv (by rw [hρ0 t ht])
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · filter_upwards [hρ, Ioo_mem_nhds h₀ h₁] with θ hρθ hθ u hu v hv
    have S' := setup_of pa hθ.1 hθ.2
    have hfθ : Continuous (arm5 θ) := S'.continuous_arm
    have hGθ : Continuous fun t => Ga θ (arm5 θ) t := continuous_Ga hfθ
    refine (integral_eq_of_hasDerivAt_off_countable _ _ (breaks_countable θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1)
      (continuous_Ca2 hfθ).continuousOn (fun t ht => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
    have htI : t ∈ Ioo (a θ) (b θ) :=
      ⟨(le_min hu.1 hv.1).trans_lt ht.1.1, ht.1.2.trans_le (max_le hu.2 hv.2)⟩
    exact (S'.hasDerivAt_Ca2 ht.2).congr_deriv (by rw [hρθ t htI])
  · have hbulk : ∀ t, Ca1d θ₀ Y₁ t * ((p + q * Ga θ₀ (arm5 θ₀) t) * sin (θ₀ - t)) -
        -((p + q * Ga θ₀ (arm5 θ₀) t) * cos (θ₀ - t)) * Ca2d θ₀ Y₂ t =
        (p + q * Ga θ₀ (arm5 θ₀) t) * (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t) := fun t => by
      simp only [Ca1d, Ca2d, dotA]
      linear_combination (-((p + q * Ga θ₀ (arm5 θ₀) t) * arm5 θ₀ t)) *
        sin_sq_add_cos_sq (θ₀ - t)
    simp only [hbulk]

/-- **Green's formula on a piece of the `B`-tail.** -/
theorem bPiece {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ < π / 2) {Y₁ Y₂ : ℝ → ℝ}
    (hY : IsCornerVariation θ₀ Y₁ Y₂) {a b : ℝ → ℝ} {a' b' p q : ℝ}
    (ha : HasDerivAt a a' θ₀) (hb : HasDerivAt b b' θ₀) (hab : a θ₀ < b θ₀)
    (ha0 : 0 ≤ a θ₀) (hb0 : b θ₀ ≤ θ₀)
    (hρ : ∀ᶠ θ in 𝓝 θ₀, ∀ t ∈ Ioo (a θ) (b θ),
      1 - rhoA θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1 (fivePhaseConstants θ).2.2 t =
        p + q * Ga θ (arm5 θ) t) :
    HasDerivAt (fun θ => ∫ t in a θ..b θ,
        EB2 θ (arm5 θ) t * ((p + q * Ga θ (arm5 θ) t) * cos (θ - t)))
      ((∫ t in a θ₀..b θ₀, (p + q * Ga θ₀ (arm5 θ₀) t) * (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t)) +
        EB2 θ₀ (arm5 θ₀) (b θ₀) * deriv (fun θ => EB1 θ (arm5 θ) (b θ)) θ₀ -
        EB2 θ₀ (arm5 θ₀) (a θ₀) * deriv (fun θ => EB1 θ (arm5 θ) (a θ)) θ₀) θ₀ := by
  have S := setup_of pa h₀ h₁
  have hf0 : Continuous (arm5 θ₀) := S.continuous_arm
  obtain ⟨ε, hε, hsU, hU1, hU2, hUt, hUi, hUa, hUr⟩ := family_ctx pa h₀ h₁
  obtain ⟨-, hUY2⟩ := ulip_Y pa hsU hU1 hU2 hUt hUi S.h0.le
  have hsn : Metric.ball θ₀ ε ∈ 𝓝 θ₀ := Metric.ball_mem_nhds θ₀ hε
  have hK : Icc (a θ₀) (b θ₀) ⊆ KK θ₀ := Icc_subset_Icc (by linarith) (by linarith)
  have hI : Icc (a θ₀) (b θ₀) ⊆ Icc 0 θ₀ := Icc_subset_Icc ha0 hb0
  have hUG : ULip (Metric.ball θ₀ ε) (KK θ₀) fun θ t => Ga θ (arm5 θ) t :=
    ((hUr.sub hUt).mul hUi).congr fun θ _ t _ => by simp only [Ga, div_eq_mul_inv]
  have hUX : ULip (Metric.ball θ₀ ε) (KK θ₀) fun θ t => EB2 θ (arm5 θ) t :=
    ((hUY2.sub (hUa.mul (ULip.trig_sub lipschitzWith_sin abs_sin_le_one))).sub
      (ULip.trig_sub lipschitzWith_cos abs_cos_le_one)).congr fun _ _ _ _ => rfl
  have hUW : ULip (Metric.ball θ₀ ε) (KK θ₀)
      fun θ t => (p + q * Ga θ (arm5 θ) t) * cos (θ - t) :=
    ((ULip.const p).add ((ULip.const q).mul hUG)).mul
      (ULip.trig_sub lipschitzWith_cos abs_cos_le_one)
  have hcont : ∀ θ ∈ Metric.ball θ₀ ε, Continuous (arm5 θ) := fun θ hθ =>
    continuous_arm5 pa (hsU hθ).1 (hsU hθ).2
  have hρ0 := hρ.self_of_nhds
  have hG0 : Continuous fun t => Ga θ₀ (arm5 θ₀) t := continuous_Ga hf0
  have hsin : ∀ t, HasDerivAt (fun θ => sin (θ - t)) (cos (θ₀ - t)) θ₀ := fun t =>
    ((hasDerivAt_id' θ₀).sub_const t).sin.congr_deriv (by simp)
  have hcos : ∀ t, HasDerivAt (fun θ => cos (θ - t)) (-sin (θ₀ - t)) θ₀ := fun t =>
    ((hasDerivAt_id' θ₀).sub_const t).cos.congr_deriv (by simp)
  refine (hasDerivAt_greenPrim (X := fun θ t => EB2 θ (arm5 θ) t)
    (W := fun θ t => (p + q * Ga θ (arm5 θ) t) * cos (θ - t))
    (E := fun θ t => EB1 θ (arm5 θ) t) (Xd := fun t => Ca2d θ₀ Y₂ t + sin (θ₀ - t))
    (Wd := fun t => q * GaD θ₀ t * cos (θ₀ - t) +
      (p + q * Ga θ₀ (arm5 θ₀) t) * -sin (θ₀ - t))
    (Xt := fun t => -((p + q * Ga θ₀ (arm5 θ₀) t) * sin (θ₀ - t)))
    (Ed := fun t => Ca1d θ₀ Y₁ t - cos (θ₀ - t))
    (S := brk θ₀) hab ha hb hsn (hUX.mono subset_rfl hK) (hUW.mono subset_rfl hK)
    (fun θ hθ => continuous_EB2 (hcont θ hθ)) (fun θ hθ => ?_)
    (fun t ht => ?_) (fun t _ => ?_)
    (brk_countable θ₀) (fun t ht htS => ?_)
    (fun t _ htS => ?_) (fun t _ htS => ?_) (fun t ht htS => ?_) ?_ ?_
    (fun t ht htS => ?_)).congr_deriv ?_
  · have := continuous_Ga (θ := θ) (hcont θ hθ)
    fun_prop
  · exact (continuousAt_Ca_joint pa h₀ h₁ hY (hI ht)).2.sub (by fun_prop)
  · exact (continuousAt_const.add (continuousAt_const.mul (continuousAt_Ga_joint pa h₀ h₁ t))).mul
      (by fun_prop)
  · exact ((hasDerivAt_Ca_fixed pa h₀ h₁ hY (hI ht) htS).2.sub (hcos t)).congr_deriv (by ring)
  · have hG := (hasDerivAt_Ga_fixed pa h₀ h₁ htS).1
    exact (((hG.const_mul q).const_add p).mul (hcos t)).congr_deriv (by ring)
  · have hc := (hasDerivAt_Ga_fixed pa h₀ h₁ htS).2
    exact ((continuousAt_const.mul hc).mul (by fun_prop)).add
      ((continuousAt_const.add (continuousAt_const.mul hG0.continuousAt)).mul (by fun_prop))
  · exact (S.hasDerivAt_EB2 (not_breaks_of_not_brk htS)).congr_deriv
      (by rw [← hρ0 t ht]; ring)
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · filter_upwards [hρ, Ioo_mem_nhds h₀ h₁] with θ hρθ hθ u hu v hv
    have S' := setup_of pa hθ.1 hθ.2
    have hfθ : Continuous (arm5 θ) := S'.continuous_arm
    have hGθ : Continuous fun t => Ga θ (arm5 θ) t := continuous_Ga hfθ
    refine (integral_eq_of_hasDerivAt_off_countable _ _ (breaks_countable θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1)
      (continuous_EB1 hfθ).continuousOn (fun t ht => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
    have htI : t ∈ Ioo (a θ) (b θ) :=
      ⟨(le_min hu.1 hv.1).trans_lt ht.1.1, ht.1.2.trans_le (max_le hu.2 hv.2)⟩
    exact (S'.hasDerivAt_EB1 ht.2).congr_deriv (by rw [hρθ t htI])
  · exact ((hasDerivAt_Ca_fixed pa h₀ h₁ hY (hI (Ioo_subset_Icc_self ht)) htS).1.sub
      (hsin t)).congr_deriv (by ring)
  · have hbulk : ∀ t, (Ca2d θ₀ Y₂ t + sin (θ₀ - t)) *
        ((p + q * Ga θ₀ (arm5 θ₀) t) * cos (θ₀ - t)) -
        -((p + q * Ga θ₀ (arm5 θ₀) t) * sin (θ₀ - t)) * (Ca1d θ₀ Y₁ t - cos (θ₀ - t)) =
        (p + q * Ga θ₀ (arm5 θ₀) t) * (dotA θ₀ Y₁ Y₂ t - arm5 θ₀ t) := fun t => by
      simp only [Ca1d, Ca2d, dotA]
      linear_combination (-((p + q * Ga θ₀ (arm5 θ₀) t) * arm5 θ₀ t)) *
        sin_sq_add_cos_sq (θ₀ - t)
    simp only [hbulk]

end

end AngledSofa.AcuteMono
