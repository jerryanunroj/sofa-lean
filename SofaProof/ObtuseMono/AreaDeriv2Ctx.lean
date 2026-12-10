import SofaProof.ObtuseMono.AreaDeriv2Corner
import SofaProof.AcuteMono.PieceCtx
import SofaProof.AcuteMono.GreenPrim

/-!
# Common data for the Green formulas of the obtuse slice integrals

Near `θ₀ ∈ (π/2, θ₂)`, `θ₀ ≠ θ₁`, there is a ball `s` on which the arm, its reflection, the
integrands `h₁`, `h₂` of the outer corner, `τ(θ) = tan (θ/2)` and `1 / sin θ` are uniformly
Lipschitz and bounded families over `t ∈ [-1, θ₀ + 1]` (`family_ctxO`); hence so is the outer
corner (`ulip_YO`), and so are `F = (f - τ) / s` and `G = (f(θ - ·) - τ) / s`.  At fixed time
off the breakpoints, `F` and `G` vary differentiably in `θ`, with a variation continuous in time
(`hasDerivAt_Fa_fixedO`, `hasDerivAt_Ga_fixedO`).  This is the obtuse analogue of
`AcuteMono.family_ctx`, the regularity used in Lemma 9.6.7 along the branch.
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory ObtuseFive FiveSofa
open AcuteMono (ULip KK ulip_ofFun_ball lipschitz_sel eventually_le_iff)
open scoped NNReal Interval

/-- The variation of `F(θ, t)` at fixed time. -/
def FaDO (θ₀ t : ℝ) : ℝ :=
  (armDO θ₀ t - 1 / cos (θ₀ / 2) ^ 2 / 2) * (sin θ₀)⁻¹ +
    (armO θ₀ t - tan (θ₀ / 2)) * (-cos θ₀ / sin θ₀ ^ 2)

/-- The variation of `G(θ, t)` at fixed time. -/
def GaDO (θ₀ t : ℝ) : ℝ :=
  (armDRO θ₀ t - 1 / cos (θ₀ / 2) ^ 2 / 2) * (sin θ₀)⁻¹ +
    (armO θ₀ (θ₀ - t) - tan (θ₀ / 2)) * (-cos θ₀ / sin θ₀ ^ 2)

theorem hasDerivAt_tan_half {θ₀ : ℝ} (hc : cos (θ₀ / 2) ≠ 0) :
    HasDerivAt (fun θ => tan (θ / 2)) (1 / cos (θ₀ / 2) ^ 2 / 2) θ₀ := by
  have := (hasDerivAt_tan hc).comp θ₀ ((hasDerivAt_id θ₀).div_const 2)
  exact this.congr_deriv (by simp; ring)

theorem continuousAt_tan_half_fst {θ₀ t₀ : ℝ} (hc : cos (θ₀ / 2) ≠ 0) :
    ContinuousAt (fun z : ℝ × ℝ => tan (z.1 / 2)) (θ₀, t₀) :=
  ContinuousAt.comp (g := tan) (f := fun z : ℝ × ℝ => z.1 / 2) (continuousAt_tan.2 hc)
    (by fun_prop)

/-- Off the breakpoints at `θ₀`, the phase is locally constant in time. -/
theorem phO_time {θ₀ t : ℝ} {u : ℝ → ℝ} (hu : ContinuousAt u t)
    (h1 : u t ≠ (obtuseFivePhaseConstants θ₀).1)
    (h2 : u t ≠ θ₀ - (obtuseFivePhaseConstants θ₀).2.1)
    (h3 : u t ≠ (obtuseFivePhaseConstants θ₀).2.1)
    (h4 : u t ≠ θ₀ - (obtuseFivePhaseConstants θ₀).1) :
    ∀ᶠ x in 𝓝 t, phO θ₀ (u x) = phO θ₀ (u t) := by
  have e1 := eventually_le_iff hu (continuousAt_const (y := (obtuseFivePhaseConstants θ₀).1)) h1
  have e2 := eventually_le_iff hu
    (continuousAt_const (y := θ₀ - (obtuseFivePhaseConstants θ₀).2.1)) h2
  have e3 := eventually_le_iff hu
    (continuousAt_const (y := (obtuseFivePhaseConstants θ₀).2.1)) h3
  have e4 := eventually_le_iff hu
    (continuousAt_const (y := θ₀ - (obtuseFivePhaseConstants θ₀).1)) h4
  filter_upwards [e1, e2, e3, e4] with x k1 k2 k3 k4
  simp only [phO, phG, phT, k1, k2, k3, k4]

section Ctx

variable (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
include po hfv

theorem continuous_armO_of {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) : Continuous (armO θ) :=
  (oSetup_branch po hfv hθ).hf

theorem trig_branch {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) : sin θ ≠ 0 ∧ cos (θ / 2) ≠ 0 :=
  trig_ne_O hθ.1 (oSetup_branch po hfv hθ).hπ

/-- The variations of the arm at fixed time are continuous in time off the breakpoints. -/
theorem continuousAt_armDO {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) {t : ℝ} (ht : t ∉ brkO θ₀) :
    ContinuousAt (armDO θ₀) t ∧ ContinuousAt (armDRO θ₀) t := by
  have hW : (gamO θ₀, t).1.1 ∈ AngW := Ico_sub_W ⟨hθ.1.le, hθ.2⟩
  have hC := (C₀_branch_pos po hfv hθ).ne'
  have hm : ContinuousAt (fun x : ℝ => ((gamO θ₀, x) : ParO × ℝ)) t :=
    continuousAt_const.prodMk continuousAt_id
  obtain ⟨h1, h2, h3, h4⟩ := not_brkO ht
  obtain ⟨r1, r2, r3, r4⟩ := not_brkO_refl ht
  constructor
  · have hj := phO_time (θ₀ := θ₀) (u := id) continuousAt_id h1 h2 h3 h4
    have hG := (contDiffAt_armQ (phO θ₀ t) (z := (gamO θ₀, t)) hW hC).continuousAt_fderiv
      (by simp)
    have : ContinuousAt
        (fun x => fderiv ℝ (armQ (phO θ₀ t)) (gamO θ₀, x) (gamOD θ₀, 0)) t :=
      (ContinuousAt.comp (g := fderiv ℝ (armQ (phO θ₀ t))) hG hm).clm_apply continuousAt_const
    refine this.congr ?_
    filter_upwards [hj] with x hx
    simp only [id] at hx
    simp only [armDO, hx]
  · have hj := phO_time (θ₀ := θ₀) (u := fun x => θ₀ - x)
      (continuousAt_const.sub continuousAt_id) r1 r2 r3 r4
    have hG := (contDiffAt_armQR (phO θ₀ (θ₀ - t)) (z := (gamO θ₀, t)) hW hC).continuousAt_fderiv
      (by simp)
    have : ContinuousAt
        (fun x => fderiv ℝ (armQR (phO θ₀ (θ₀ - t))) (gamO θ₀, x) (gamOD θ₀, 0)) t :=
      (ContinuousAt.comp (g := fderiv ℝ (armQR (phO θ₀ (θ₀ - t)))) hG hm).clm_apply
        continuousAt_const
    refine this.congr ?_
    filter_upwards [hj] with x hx
    simp only [armDRO, hx]

theorem continuousAt_Fa_jointO {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁) (t₀ : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => Fa z.1 (armO z.1) z.2) (θ₀, t₀) := by
  obtain ⟨hs0, hc0⟩ := trig_branch po hfv hθ
  have hA := continuousAt_armO po hfv (x := t₀) hθ hne
  simp only [Fa]
  exact (hA.sub (continuousAt_tan_half_fst hc0)).div
    (continuous_sin.comp continuous_fst).continuousAt hs0

theorem continuousAt_Ga_jointO {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁) (t₀ : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => Ga z.1 (armO z.1) z.2) (θ₀, t₀) := by
  obtain ⟨hs0, hc0⟩ := trig_branch po hfv hθ
  have hR : ContinuousAt (fun z : ℝ × ℝ => armO z.1 (z.1 - z.2)) (θ₀, t₀) := by
    have := continuousAt_armO po hfv (x := θ₀ - t₀) hθ hne
    exact ContinuousAt.comp (g := fun q : ℝ × ℝ => armO q.1 q.2)
      (f := fun z : ℝ × ℝ => (z.1, z.1 - z.2)) this (by fun_prop)
  simp only [Ga]
  exact (hR.sub (continuousAt_tan_half_fst hc0)).div
    (continuous_sin.comp continuous_fst).continuousAt hs0

variable (hG : GerverSimple) (hO : ObtuseSimple)
include hG hO

theorem hasDerivAt_Fa_fixedO {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁) {t : ℝ}
    (ht : t ∉ brkO θ₀) :
    HasDerivAt (fun θ => Fa θ (armO θ) t) (FaDO θ₀ t) θ₀ ∧ ContinuousAt (FaDO θ₀) t := by
  obtain ⟨hs0, hc0⟩ := trig_branch po hfv hθ
  have hA := hasDerivAt_armO po hfv hG hO hθ hne ht
  have hinv : HasDerivAt (fun θ => (sin θ)⁻¹) (-cos θ₀ / sin θ₀ ^ 2) θ₀ :=
    (hasDerivAt_sin θ₀).inv hs0
  refine ⟨((hA.sub (hasDerivAt_tan_half hc0)).mul hinv).congr_of_eventuallyEq
    (Eventually.of_forall fun θ => by simp only [Fa, div_eq_mul_inv, Pi.sub_apply, Pi.mul_apply]), ?_⟩
  have hc := (continuousAt_armDO po hfv hθ ht).1
  have hf := continuous_armO_of po hfv hθ
  unfold FaDO
  exact ((hc.sub continuousAt_const).mul continuousAt_const).add
    ((hf.continuousAt.sub continuousAt_const).mul continuousAt_const)

theorem hasDerivAt_Ga_fixedO {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁) {t : ℝ}
    (ht : t ∉ brkO θ₀) :
    HasDerivAt (fun θ => Ga θ (armO θ) t) (GaDO θ₀ t) θ₀ ∧ ContinuousAt (GaDO θ₀) t := by
  obtain ⟨hs0, hc0⟩ := trig_branch po hfv hθ
  have hR := hasDerivAt_armO_refl po hfv hG hO hθ hne ht
  have hinv : HasDerivAt (fun θ => (sin θ)⁻¹) (-cos θ₀ / sin θ₀ ^ 2) θ₀ :=
    (hasDerivAt_sin θ₀).inv hs0
  refine ⟨((hR.sub (hasDerivAt_tan_half hc0)).mul hinv).congr_of_eventuallyEq
    (Eventually.of_forall fun θ => by simp only [Ga, div_eq_mul_inv, Pi.sub_apply, Pi.mul_apply]), ?_⟩
  have hc := (continuousAt_armDO po hfv hθ ht).2
  have hf := continuous_armO_of po hfv hθ
  unfold GaDO
  exact ((hc.sub continuousAt_const).mul continuousAt_const).add
    (((hf.comp (continuous_sub_left θ₀)).continuousAt.sub continuousAt_const).mul
      continuousAt_const)

/-- Uniform Lipschitz bounds for the arm and its reflection along the branch. -/
theorem lipschitz_armO {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁) {K : Set ℝ}
    (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∃ ε > 0, Metric.ball θ₀ ε ⊆ URg ∧ ∀ x ∈ K,
      LipschitzOnWith C (fun θ => armO θ x) (Metric.ball θ₀ ε) ∧
      LipschitzOnWith C (fun θ => armO θ (θ - x)) (Metric.ball θ₀ ε) := by
  have hγ := hasStrictDerivAt_gamO po hG hO hθ hne
  have hU : URg ∈ 𝓝 θ₀ := isOpen_URg.mem_nhds ⟨hθ, hne⟩
  have hW : θ₀ ∈ AngW := Ico_sub_W ⟨hθ.1.le, hθ.2⟩
  have hC := (C₀_branch_pos po hfv hθ).ne'
  obtain ⟨C₁, ε₁, hε₁, hb₁, hL₁⟩ := lipschitz_sel (ι := Fin 6) hγ hK
    (G := fun j z => armQ j z)
    (fun j t _ => contDiffAt_armQ j (z := (gamO θ₀, t)) hW hC) hU (F := fun θ x => armO θ x)
    (fun x _ => continuousOn_armO_param po hfv)
    (fun θ _ x _ => ⟨phO θ x, armO_eq_phase θ x⟩)
  obtain ⟨C₂, ε₂, hε₂, hb₂, hL₂⟩ := lipschitz_sel (ι := Fin 6) hγ hK
    (G := fun j z => armQR j z)
    (fun j t _ => contDiffAt_armQR j (z := (gamO θ₀, t)) hW hC) hU
    (F := fun θ x => armO θ (θ - x))
    (fun x _ => continuousOn_armO_refl_param po hfv)
    (fun θ _ x _ => ⟨phO θ (θ - x), by rw [armO_eq_phase θ (θ - x)]; rfl⟩)
  refine ⟨max C₁ C₂, min ε₁ ε₂, lt_min hε₁ hε₂,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hb₁, fun x hx => ⟨?_, ?_⟩⟩
  · exact ((hL₁ x hx).weaken (le_max_left _ _)).mono
      (Metric.ball_subset_ball (min_le_left _ _))
  · exact ((hL₂ x hx).weaken (le_max_right _ _)).mono
      (Metric.ball_subset_ball (min_le_right _ _))

/-- **The families of the Green formulas** along the obtuse branch. -/
theorem family_ctxO {θ₀ : ℝ} (hθ : θ₀ ∈ Ioo (π / 2) θ₂) (hne : θ₀ ≠ θ₁) :
    ∃ ε > 0, Metric.ball θ₀ ε ⊆ URg ∧
      ULip (Metric.ball θ₀ ε) (KK θ₀) hY1O ∧ ULip (Metric.ball θ₀ ε) (KK θ₀) hY2O ∧
      ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ _ => tan (θ / 2)) ∧
      ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ _ => (sin θ)⁻¹) ∧
      ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ x => armO θ x) ∧
      ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ x => armO θ (θ - x)) := by
  obtain ⟨hs0, hc20⟩ := trig_branch po hfv hθ
  have htan : ContDiffAt ℝ 1 (fun θ => tan (θ / 2)) θ₀ := by
    have : ContDiffAt ℝ 1 tan (θ₀ / 2) := (contDiffAt_tan.2 hc20).of_le le_top
    exact this.comp θ₀ (f := fun θ : ℝ => θ / 2) (by fun_prop)
  have hinv : ContDiffAt ℝ 1 (fun θ => (sin θ)⁻¹) θ₀ := by
    have : ContDiffAt ℝ 1 sin θ₀ := contDiff_sin.contDiffAt
    exact this.inv hs0
  obtain ⟨Ct, nt, hnt, hLt⟩ := htan.exists_lipschitzOnWith
  obtain ⟨Ci, ni, hni, hLi⟩ := hinv.exists_lipschitzOnWith
  obtain ⟨C, ε₁, hε₁, hb₁, hL⟩ := lipschitz_hYO po hfv hG hO hθ hne (K := KK θ₀) isCompact_Icc
  obtain ⟨C', ε₂, hε₂, hb₂, hL'⟩ := lipschitz_armO po hfv hG hO hθ hne (K := KK θ₀)
    isCompact_Icc
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hnt hni)
    (inter_mem (Metric.ball_mem_nhds θ₀ hε₁) (Metric.ball_mem_nhds θ₀ hε₂)))
  have hs1 : Metric.ball θ₀ ε ⊆ Metric.ball θ₀ ε₁ := fun θ hθ => (hεs hθ).2.1
  have hs2 : Metric.ball θ₀ ε ⊆ Metric.ball θ₀ ε₂ := fun θ hθ => (hεs hθ).2.2
  have hf0 : Continuous (armO θ₀) := continuous_armO_of po hfv hθ
  have hbd : ∀ k : ℝ → ℝ, Continuous k → ∃ M, ∀ x ∈ KK θ₀, |k x| ≤ M := fun k hk => by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := θ₀ + 1)).exists_bound_of_continuousOn
      hk.continuousOn
    exact ⟨M, fun x hx => by simpa using hM x hx⟩
  have hc1 : Continuous (hY1O θ₀) := by unfold hY1O; fun_prop
  have hc2 : Continuous (hY2O θ₀) := by unfold hY2O; fun_prop
  obtain ⟨M1, hM1⟩ := hbd _ hc1
  obtain ⟨M2, hM2⟩ := hbd _ hc2
  obtain ⟨M3, hM3⟩ := hbd _ hf0
  obtain ⟨M4, hM4⟩ := hbd (fun x => armO θ₀ (θ₀ - x)) (by fun_prop)
  refine ⟨ε, hε, hs1.trans hb₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact AcuteMono.ULip.of_lip_ball (fun x hx => (hL x hx).1.mono hs1) hM1 hε
  · exact AcuteMono.ULip.of_lip_ball (fun x hx => (hL x hx).2.mono hs1) hM2 hε
  · exact ulip_ofFun_ball _ hLt (fun θ hθ => (hεs hθ).1.1) hε
  · exact ulip_ofFun_ball _ hLi (fun θ hθ => (hεs hθ).1.2) hε
  · exact AcuteMono.ULip.of_lip_ball (fun x hx => (hL' x hx).1.mono hs2) hM3 hε
  · exact AcuteMono.ULip.of_lip_ball (fun x hx => (hL' x hx).2.mono hs2) hM4 hε

end Ctx

section Y

variable (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
include po hfv

/-- The outer corner, `F` and `G` are uniformly Lipschitz families. -/
theorem ulip_YO {θ₀ ε : ℝ} (hs : Metric.ball θ₀ ε ⊆ URg)
    (h1 : ULip (Metric.ball θ₀ ε) (KK θ₀) hY1O) (h2 : ULip (Metric.ball θ₀ ε) (KK θ₀) hY2O)
    (ht : ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ _ => tan (θ / 2)))
    (hi : ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ _ => (sin θ)⁻¹))
    (ha : ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ x => armO θ x))
    (hr : ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ x => armO θ (θ - x))) (hθ₀ : 0 ≤ θ₀) :
    ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ t => Y1 θ (armO θ) t) ∧
      ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ t => Y2 θ (armO θ) t) ∧
      ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ t => Fa θ (armO θ) t) ∧
      ULip (Metric.ball θ₀ ε) (KK θ₀) (fun θ t => Ga θ (armO θ) t) := by
  have h0 : (0 : ℝ) ∈ KK θ₀ := ⟨by norm_num, by linarith⟩
  have hc : ∀ θ ∈ Metric.ball θ₀ ε, Continuous (armO θ) := fun θ hθ =>
    continuous_armO_of po hfv (hs hθ).1
  have p1 := h1.primitive (fun θ hθ => by have := hc θ hθ; unfold hY1O; fun_prop) h0
  have p2 := h2.primitive (fun θ hθ => by have := hc θ hθ; unfold hY2O; fun_prop) h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ht.sub (p1.mul hi)).congr fun θ _ t _ => by
      rw [Y1_armO_eq]; ring
  · exact ((AcuteMono.ULip.const 1).add (p2.mul hi)).congr fun θ _ t _ => by
      rw [Y2_armO_eq]; ring
  · exact ((ha.sub ht).mul hi).congr fun θ _ t _ => by simp only [Fa, div_eq_mul_inv]
  · exact ((hr.sub ht).mul hi).congr fun θ _ t _ => by simp only [Ga, div_eq_mul_inv]

end Y

end AngledSofa.ObtuseMono
