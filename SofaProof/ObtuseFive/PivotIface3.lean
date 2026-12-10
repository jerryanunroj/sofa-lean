import SofaProof.ObtuseFive.PivotIface2

/-!
# First variations at the interface: the computation (Section 16.4.3)

At a point `p₀` with `θ₀ ∈ AngW`, `ψ₀ = θ₀/2` and `Δ(p₀) = 0` (a root on the interface), we
compute the first variations of the junctions and the moments in terms of `dΔ`
(`fderiv_JG_apply`, `fderiv_JOf_apply`, `fderiv_MIG_apply`, `fderiv_MRG_apply`).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology Asymptotics AngledSofa.FivePhase

local notation "P" => ℝ × ℝ × ℝ × ℝ

theorem contDiffOn_DeltaI : ContDiffOn ℝ 1 DeltaI SP := by
  unfold DeltaI
  exact (cd_fMid isOpen_SP cdP1 SP_W cdP2 cdP4 (cdP1.sub cdP3)).sub
    (cd_gII isOpen_SP cdP1 SP_W cdP2 cdP4 cdP3)

section At

variable {p0 : P}

theorem diffAt_of_SP {f : P → ℝ} (hf : ContDiffOn ℝ 1 f SP) (hW : p0.1 ∈ AngW) :
    DifferentiableAt ℝ f p0 :=
  (hf.contDiffAt (isOpen_SP.mem_nhds hW)).differentiableAt (by norm_num)

theorem contAt_of_SP {f : P → ℝ} (hf : ContDiffOn ℝ 1 f SP) (hW : p0.1 ∈ AngW) :
    ContinuousAt f p0 :=
  (diffAt_of_SP hf hW).continuousAt

theorem contAt_cot (hW : p0.1 ∈ AngW) : ContinuousAt (fun p : P => cos p.1 / sin p.1) p0 :=
  ((continuous_cos.comp continuous_fst).continuousAt).div
    ((continuous_sin.comp continuous_fst).continuousAt) (sin_pos_W hW).ne'

theorem hasFDerivAt_JG (hW : p0.1 ∈ AngW) (h0 : DeltaI p0 = 0) :
    HasFDerivAt JG (exp (cos p0.1 / sin p0.1 * (p0.2.2.1 - p0.2.1)) •
      fderiv ℝ DeltaI p0) p0 := by
  have hD := (diffAt_of_SP contDiffOn_DeltaI hW).hasFDerivAt
  have hg : ContinuousAt (fun p : P => exp (cos p.1 / sin p.1 * (p.2.2.1 - p.2.1))) p0 :=
    Real.continuous_exp.continuousAt.comp ((contAt_cot hW).mul (by fun_prop))
  have e : JG = fun p => DeltaI p * exp (cos p.1 / sin p.1 * (p.2.2.1 - p.2.1)) := by
    funext p; rw [JG_eq, mul_comm]
  rw [e]
  exact hasFDerivAt_mul_vanish hD h0 hg

/-- The integrand of the folded middle piece. -/
def Hfold (w : ℝ → ℝ → ℝ) (q : P × ℝ) : ℝ :=
  (fMid q.1.1 q.1.2.1 q.1.2.2.2 (q.1.1 - q.2) - gII q.1.1 q.1.2.1 q.1.2.2.2 q.2) / sin q.1.1 *
    w q.1.2.1 q.2

theorem hasFDerivAt_RW (hW : p0.1 ∈ AngW) (hψ : p0.2.2.1 = p0.1 / 2) (h0 : DeltaI p0 = 0)
    {w : ℝ → ℝ → ℝ} (hw : ContDiffOn ℝ 1 (fun q : P × ℝ => w q.1.2.1 q.2) (SP ×ˢ univ)) :
    HasFDerivAt (fun p : P => RW (w p.2.1) p) (0 : P →L[ℝ] ℝ) p0 := by
  have h1 := cd_lift (Z := P) (S := SP) (cdP1 (T := SP))
  have hH : ContDiffOn ℝ 1 (Hfold w) (SP ×ˢ univ) := by
    unfold Hfold
    exact (((cd_fMid isOpen_SPx h1 SPx_W (cd_lift cdP2) (cd_lift cdP4)
      (h1.sub contDiffOn_snd)).sub (cd_gII isOpen_SPx h1 SPx_W (cd_lift cdP2) (cd_lift cdP4)
      contDiffOn_snd)).div (cd_sin h1) fun q hq => (sin_pos_W (SPx_W q hq)).ne').mul hw
  have hc : ContinuousAt (Hfold w) (p0, p0.1 / 2) :=
    (hH.continuousOn).continuousAt (isOpen_SPx.mem_nhds ⟨hW, mem_univ _⟩)
  have hz : Hfold w (p0, p0.1 / 2) = 0 := by
    simp only [Hfold]
    have : fMid p0.1 p0.2.1 p0.2.2.2 (p0.1 - p0.1 / 2) - gII p0.1 p0.2.1 p0.2.2.2 (p0.1 / 2) = 0 := by
      rw [← hψ]; exact h0
    rw [this, zero_div, zero_mul]
  exact hasFDerivAt_fold hψ hc hz

/-- The two weights of the moments. -/
def wS (φ t : ℝ) : ℝ := sin (t - φ)
def wC (φ t : ℝ) : ℝ := cos (t - φ)

theorem cd_wS : ContDiffOn ℝ 1 (fun q : P × ℝ => wS q.1.2.1 q.2) (SP ×ˢ univ) := cd_sinshift
theorem cd_wC : ContDiffOn ℝ 1 (fun q : P × ℝ => wC q.1.2.1 q.2) (SP ×ˢ univ) := cd_cosshift

theorem contAt_KI (hW : p0.1 ∈ AngW) :
    ContinuousAt (fun p : P => KW (wS p.2.1) p / sin p.1) p0 := by
  have hk := contAt_cot hW
  have e : (fun p : P => KW (wS p.2.1) p / sin p.1) = fun p : P =>
      (exp (cos p.1 / sin p.1 * (p.2.2.1 - p.2.1)) - cos p.1 / sin p.1 * sin (p.2.2.1 - p.2.1) -
        cos (p.2.2.1 - p.2.1)) / (1 + (cos p.1 / sin p.1) ^ 2) / sin p.1 := by
    funext p; rw [← KI_eq p]; rfl
  rw [e]
  exact ((((Real.continuous_exp.continuousAt.comp (hk.mul (by fun_prop))).sub
    (hk.mul (by fun_prop))).sub (by fun_prop)).div (continuousAt_const.add (hk.pow 2))
    (by show (1:ℝ) + (cos p0.1 / sin p0.1) ^ 2 ≠ 0; positivity)).div (by fun_prop) (sin_pos_W hW).ne'

theorem contAt_KR (hW : p0.1 ∈ AngW) :
    ContinuousAt (fun p : P => KW (wC p.2.1) p / sin p.1) p0 := by
  have hk := contAt_cot hW
  have e : (fun p : P => KW (wC p.2.1) p / sin p.1) = fun p : P =>
      (sin (p.2.2.1 - p.2.1) - cos p.1 / sin p.1 * cos (p.2.2.1 - p.2.1) +
        cos p.1 / sin p.1 * exp (cos p.1 / sin p.1 * (p.2.2.1 - p.2.1))) /
        (1 + (cos p.1 / sin p.1) ^ 2) / sin p.1 := by
    funext p; rw [← KR_eq p]; rfl
  rw [e]
  exact ((((by fun_prop : ContinuousAt (fun p : P => sin (p.2.2.1 - p.2.1)) p0).sub
    (hk.mul (by fun_prop))).add (hk.mul (Real.continuous_exp.continuousAt.comp
      (hk.mul (by fun_prop))))).div (continuousAt_const.add (hk.pow 2))
    (by show (1:ℝ) + (cos p0.1 / sin p0.1) ^ 2 ≠ 0; positivity)).div (by fun_prop) (sin_pos_W hW).ne'

theorem hasFDerivAt_MIG (hW : p0.1 ∈ AngW) (hψ : p0.2.2.1 = p0.1 / 2) (h0 : DeltaI p0 = 0) :
    HasFDerivAt MIG (fderiv ℝ (fun p : P => momentIO p.1 p.2.1 p.2.2.1 p.2.2.2) p0 +
      (KW (wS p0.2.1) p0 / sin p0.1) • fderiv ℝ DeltaI p0) p0 := by
  have hD := (diffAt_of_SP contDiffOn_DeltaI hW).hasFDerivAt
  have hM := (diffAt_of_SP contDiffOn_MIO hW).hasFDerivAt
  have hV := hasFDerivAt_mul_vanish hD h0 (contAt_KI hW)
  have hR := hasFDerivAt_RW hW hψ h0 cd_wS
  have e : MIG = fun p : P => momentIO p.1 p.2.1 p.2.2.1 p.2.2.2 +
      DeltaI p * (KW (wS p.2.1) p / sin p.1) + RW (wS p.2.1) p := by
    funext p; rw [MIG_eq_iface]
    have h : (fun t => sin (t - p.2.1)) = wS p.2.1 := rfl
    rw [h]; ring
  rw [e]
  have := (hM.add hV).add hR
  rw [add_zero] at this
  exact this

theorem hasFDerivAt_MRG (hW : p0.1 ∈ AngW) (hψ : p0.2.2.1 = p0.1 / 2) (h0 : DeltaI p0 = 0) :
    HasFDerivAt MRG (fderiv ℝ (fun p : P => momentRO p.1 p.2.1 p.2.2.1 p.2.2.2) p0 +
      (KW (wC p0.2.1) p0 / sin p0.1) • fderiv ℝ DeltaI p0) p0 := by
  have hD := (diffAt_of_SP contDiffOn_DeltaI hW).hasFDerivAt
  have hM := (diffAt_of_SP contDiffOn_MRO hW).hasFDerivAt
  have hV := hasFDerivAt_mul_vanish hD h0 (contAt_KR hW)
  have hR := hasFDerivAt_RW hW hψ h0 cd_wC
  have e : MRG = fun p : P => momentRO p.1 p.2.1 p.2.2.1 p.2.2.2 +
      DeltaI p * (KW (wC p.2.1) p / sin p.1) + RW (wC p.2.1) p := by
    funext p; rw [MRG_eq_iface]
    have h : (fun t => cos (t - p.2.1)) = wC p.2.1 := rfl
    rw [h]; ring
  rw [e]
  have := (hM.add hV).add hR
  rw [add_zero] at this
  exact this

end At

end AngledSofa.ObtuseFive
