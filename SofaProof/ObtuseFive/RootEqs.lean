import SofaProof.ObtuseFive.SignsRelaxed
import SofaProof.AcuteMono.Joint

/-!
# Joint continuity of the five-phase equations for obtuse angles (Section 16.4.3)

The compactness argument of Section 16.4.3 passes the equations of the two systems to limits of
roots.  We write both systems through functions of `p = (θ, φ, ψ, λ)` that are continuous on the
strip `π/2 ≤ θ < 2π/3` for all cuts, including the edges of the phase triangles:

* the Gerver-type system through the junction `JG` and the moments `MIG`, `MRG`, in which the
  reflected arm is written as `fIV (θ - t)` on `[φ, ψ]` and `fMid (θ - t)` on `[ψ, θ - ψ]`;
* the obtuse-type system through `JOf`, `MIOf`, `MROf` (the junction (J_O) and the moments of
  `gII`);
* the normalized offsets `Uf = u`, `Vf = v - 1` and the length `Lf = L`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology MeasureTheory
open AngledSofa.FivePhase
open AngledSofa.AcuteMono (continuous_linODE_param' continuous_cot)

/-- The angles `π/2 ≤ θ < 2π/3`. -/
def AngStrip : Set ℝ := Ico (π / 2) (2 * π / 3)

theorem sin_pos_strip {θ : ℝ} (h : θ ∈ AngStrip) : 0 < sin θ :=
  sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, h.1]) (by linarith [pi_pos, h.2])

theorem cos_half_pos_strip {θ : ℝ} (h : θ ∈ AngStrip) : 0 < cos (θ / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, h.1], by linarith [pi_pos, h.2]⟩

theorem kappa_neg_strip {θ : ℝ} (h : θ ∈ AngStrip) : kappa3Sq θ < 0 := by
  obtain ⟨-, -, hc1, hc0, -⟩ := obtuse_trig h.1 h.2
  have hs := sin_pos_strip h
  unfold kappa3Sq
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

theorem C₀_strip {θ : ℝ} (h : θ ∈ AngStrip) (ξ : ℝ) :
    C₀ θ ξ = cos (sqrt (-kappa3Sq θ) * ξ) := by
  rw [C₀, if_neg (not_le.mpr (kappa_neg_strip h))]

theorem S₁_strip {θ : ℝ} (h : θ ∈ AngStrip) (ξ : ℝ) :
    S₁ θ ξ = sin (sqrt (-kappa3Sq θ) * ξ) / sqrt (-kappa3Sq θ) := by
  have hk : 0 < sqrt (-kappa3Sq θ) := Real.sqrt_pos.mpr (by linarith [kappa_neg_strip h])
  rw [eq_div_iff hk.ne', mul_comm, sqrt_mul_S₁_of_neg (kappa_neg_strip h)]

section Param

variable {X : Type*} [TopologicalSpace X] {θ : X → ℝ} (hθ : Continuous θ)
  (hθs : ∀ p, θ p ∈ AngStrip)
include hθ hθs

theorem sin_ne_param (p : X) : sin (θ p) ≠ 0 := (sin_pos_strip (hθs p)).ne'

theorem cont_tan_half : Continuous fun p => tan (θ p / 2) := by
  have : (fun p => tan (θ p / 2)) = fun p => sin (θ p / 2) / cos (θ p / 2) :=
    funext fun p => tan_eq_sin_div_cos _
  rw [this]
  exact Continuous.div (by fun_prop) (by fun_prop) fun p => (cos_half_pos_strip (hθs p)).ne'

theorem cont_fI' {lam t : X → ℝ} (hl : Continuous lam) (ht : Continuous t) :
    Continuous fun p => fI (θ p) (lam p) (t p) := by
  unfold fI
  refine Continuous.add (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_) (by fun_prop)
  exact mul_ne_zero two_ne_zero (sin_ne_param hθ hθs p)

theorem cont_gI' {lam t : X → ℝ} (hl : Continuous lam) (ht : Continuous t) :
    Continuous fun p => gI (θ p) (lam p) (t p) := by
  unfold gI
  refine Continuous.add (Continuous.sub (by fun_prop)
    (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_)) (by fun_prop)
  exact mul_ne_zero two_ne_zero (sin_ne_param hθ hθs p)

theorem cont_fMid' {φ lam t : X → ℝ} (hφ : Continuous φ) (hl : Continuous lam)
    (ht : Continuous t) : Continuous fun p => fMid (θ p) (φ p) (lam p) (t p) := by
  unfold fMid
  refine continuous_linODE_param' (continuous_cot hθ (sin_ne_param hθ hθs)) ?_ hφ
    (cont_fI' hθ hθs hl hφ) ht
  change Continuous fun q : X × ℝ => tan (θ q.1 / 2) / sin (θ q.1)
  exact Continuous.div ((cont_tan_half hθ hθs).comp continuous_fst) (by fun_prop)
    fun q => sin_ne_param hθ hθs q.1

theorem cont_gII' {φ lam t : X → ℝ} (hφ : Continuous φ) (hl : Continuous lam)
    (ht : Continuous t) : Continuous fun p => gII (θ p) (φ p) (lam p) (t p) := by
  unfold gII
  refine continuous_linODE_param' (continuous_cot hθ (sin_ne_param hθ hθs)).neg ?_ hφ
    (cont_gI' hθ hθs hl hφ) ht
  have hM : Continuous fun q : X × ℝ => fMid (θ q.1) (φ q.1) (lam q.1) q.2 :=
    cont_fMid' (hθ.comp continuous_fst) (fun q => hθs q.1) (hφ.comp continuous_fst)
      (hl.comp continuous_fst) continuous_snd
  have hT := (cont_tan_half hθ hθs).comp (continuous_fst (X := X) (Y := ℝ))
  change Continuous fun q : X × ℝ => 1 / 2 - tan (θ q.1 / 2) / (2 * sin (θ q.1)) -
    fMid (θ q.1) (φ q.1) (lam q.1) q.2 / (2 * sin (θ q.1))
  have hne : ∀ q : X × ℝ, 2 * sin (θ q.1) ≠ 0 := fun q =>
    mul_ne_zero two_ne_zero (sin_ne_param hθ hθs q.1)
  exact (continuous_const.sub (Continuous.div hT (by fun_prop) hne)).sub
    (Continuous.div hM (by fun_prop) hne)

theorem cont_fIV' {φ ψ lam t : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hl : Continuous lam) (ht : Continuous t) :
    Continuous fun p => fIV (θ p) (φ p) (ψ p) (lam p) (t p) := by
  unfold fIV
  refine continuous_linODE_param' (continuous_cot hθ (sin_ne_param hθ hθs)) ?_ (by fun_prop)
    (cont_fMid' hθ hθs hφ hl (by fun_prop)) ht
  have hM : Continuous fun q : X × ℝ => fMid (θ q.1) (φ q.1) (lam q.1) (θ q.1 - q.2) :=
    cont_fMid' (hθ.comp continuous_fst) (fun q => hθs q.1) (hφ.comp continuous_fst)
      (hl.comp continuous_fst) (by fun_prop)
  have hT := (cont_tan_half hθ hθs).comp (continuous_fst (X := X) (Y := ℝ))
  change Continuous fun q : X × ℝ =>
    (fMid (θ q.1) (φ q.1) (lam q.1) (θ q.1 - q.2) + tan (θ q.1 / 2)) / (2 * sin (θ q.1)) - 1 / 2
  have hne : ∀ q : X × ℝ, 2 * sin (θ q.1) ≠ 0 := fun q =>
    mul_ne_zero two_ne_zero (sin_ne_param hθ hθs q.1)
  exact (Continuous.div (hM.add hT) (by fun_prop) hne).sub continuous_const

theorem cont_kappa : Continuous fun p => sqrt (-kappa3Sq (θ p)) := by
  unfold kappa3Sq
  refine Continuous.sqrt (Continuous.neg (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_))
  have := sin_ne_param hθ hθs p
  positivity

theorem cont_C₀' {ξ : X → ℝ} (hξ : Continuous ξ) : Continuous fun p => C₀ (θ p) (ξ p) := by
  have e : (fun p => C₀ (θ p) (ξ p)) = fun p => cos (sqrt (-kappa3Sq (θ p)) * ξ p) :=
    funext fun p => C₀_strip (hθs p) _
  rw [e]
  have := cont_kappa hθ hθs
  fun_prop

theorem cont_S₁' {ξ : X → ℝ} (hξ : Continuous ξ) : Continuous fun p => S₁ (θ p) (ξ p) := by
  have e : (fun p => S₁ (θ p) (ξ p)) =
      fun p => sin (sqrt (-kappa3Sq (θ p)) * ξ p) / sqrt (-kappa3Sq (θ p)) :=
    funext fun p => S₁_strip (hθs p) _
  rw [e]
  have := cont_kappa hθ hθs
  refine Continuous.div (by fun_prop) this fun p => ?_
  exact (Real.sqrt_pos.mpr (by linarith [kappa_neg_strip (hθs p)])).ne'

end Param

/-! ## The residuals as functions of `p = (θ, φ, ψ, λ)` -/

/-- The parameter points whose angle lies in the strip. -/
def SQ : Set (ℝ × ℝ × ℝ × ℝ) := {p | p.1 ∈ AngStrip}

/-- The Gerver-type junction residual (P). -/
def JG (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  fIV p.1 p.2.1 p.2.2.1 p.2.2.2 (p.1 - p.2.1) - gI p.1 p.2.2.2 p.2.1

/-- The reflected Gerver-type arm `G - 1` on `[φ, ψ]`. -/
def yIV (p : ℝ × ℝ × ℝ × ℝ) (t : ℝ) : ℝ :=
  (fIV p.1 p.2.1 p.2.2.1 p.2.2.2 (p.1 - t) - tan (p.1 / 2)) / sin p.1 - 1

/-- The reflected Gerver-type arm `G - 1` on `[ψ, θ - ψ]`. -/
def yM (p : ℝ × ℝ × ℝ × ℝ) (t : ℝ) : ℝ :=
  (fMid p.1 p.2.1 p.2.2.2 (p.1 - t) - tan (p.1 / 2)) / sin p.1 - 1

/-- The Gerver-type sine moment (I), split at `ψ`. -/
def MIG (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (∫ t in p.2.1..p.2.2.1, yIV p t * sin (t - p.2.1)) +
    ∫ t in p.2.2.1..p.1 - p.2.2.1, yM p t * sin (t - p.2.1)

/-- The Gerver-type cosine moment (R), split at `ψ`. -/
def MRG (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (∫ t in p.2.1..p.2.2.1, yIV p t * cos (t - p.2.1)) +
    (∫ t in p.2.2.1..p.1 - p.2.2.1, yM p t * cos (t - p.2.1)) -
    (fI p.1 p.2.2.2 p.2.1 - tan (p.1 / 2))

/-- The obtuse junction (J_O) residual. -/
def JOf (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (fMid p.1 p.2.1 p.2.2.2 (p.1 - p.2.2.1) - gII p.1 p.2.1 p.2.2.2 (p.1 - p.2.2.1)) * sin p.1 *
      C₀ p.1 (p.2.2.1 - p.1 / 2) +
    S₁ p.1 (p.2.2.1 - p.1 / 2) *
      ((cos p.1 + 1 / 2) *
          (fMid p.1 p.2.1 p.2.2.2 (p.1 - p.2.2.1) + gII p.1 p.2.1 p.2.2.2 (p.1 - p.2.2.1)) +
        tan (p.1 / 2) - sin p.1)

/-- The normalized offset `u = (f(φ) - τ) / s`. -/
def Uf (p : ℝ × ℝ × ℝ × ℝ) : ℝ := (fI p.1 p.2.2.2 p.2.1 - tan (p.1 / 2)) / sin p.1

/-- The normalized offset `v - 1 = (g(φ) - τ) / s - 1`. -/
def Vf (p : ℝ × ℝ × ℝ × ℝ) : ℝ := (gI p.1 p.2.2.2 p.2.1 - tan (p.1 / 2)) / sin p.1 - 1

/-- The length `L = θ - ψ - φ` of the matching interval. -/
def Lf (p : ℝ × ℝ × ℝ × ℝ) : ℝ := p.1 - p.2.2.1 - p.2.1

theorem junctionO_iff_JOf {θ φ ψ lam : ℝ} : junctionO θ φ ψ lam ↔ JOf (θ, φ, ψ, lam) = 0 :=
  Iff.rfl

private theorem coords_SQ :
    Continuous (fun q : SQ => (q : ℝ × ℝ × ℝ × ℝ).1) ∧
    Continuous (fun q : SQ => (q : ℝ × ℝ × ℝ × ℝ).2.1) ∧
    Continuous (fun q : SQ => (q : ℝ × ℝ × ℝ × ℝ).2.2.1) ∧
    Continuous (fun q : SQ => (q : ℝ × ℝ × ℝ × ℝ).2.2.2) :=
  ⟨continuous_fst.comp continuous_subtype_val,
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val),
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)),
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))⟩

private theorem coords_SQR :
    Continuous (fun r : SQ × ℝ => (r.1 : ℝ × ℝ × ℝ × ℝ).1) ∧
    Continuous (fun r : SQ × ℝ => (r.1 : ℝ × ℝ × ℝ × ℝ).2.1) ∧
    Continuous (fun r : SQ × ℝ => (r.1 : ℝ × ℝ × ℝ × ℝ).2.2.1) ∧
    Continuous (fun r : SQ × ℝ => (r.1 : ℝ × ℝ × ℝ × ℝ).2.2.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := coords_SQ
  exact ⟨h1.comp continuous_fst, h2.comp continuous_fst, h3.comp continuous_fst,
    h4.comp continuous_fst⟩

theorem continuousOn_JG : ContinuousOn JG SQ := by
  rw [continuousOn_iff_continuous_domRestrict]
  obtain ⟨h1, h2, h3, h4⟩ := coords_SQ
  have hθs : ∀ q : SQ, (q : ℝ × ℝ × ℝ × ℝ).1 ∈ AngStrip := fun q => q.2
  exact (cont_fIV' h1 hθs h2 h3 h4 (h1.sub h2)).sub (cont_gI' h1 hθs h4 h2)

theorem continuousOn_Uf : ContinuousOn Uf SQ := by
  rw [continuousOn_iff_continuous_domRestrict]
  obtain ⟨h1, h2, h3, h4⟩ := coords_SQ
  have hθs : ∀ q : SQ, (q : ℝ × ℝ × ℝ × ℝ).1 ∈ AngStrip := fun q => q.2
  exact Continuous.div ((cont_fI' h1 hθs h4 h2).sub (cont_tan_half h1 hθs)) (by fun_prop)
    fun q => sin_ne_param h1 hθs q

theorem continuousOn_Vf : ContinuousOn Vf SQ := by
  rw [continuousOn_iff_continuous_domRestrict]
  obtain ⟨h1, h2, h3, h4⟩ := coords_SQ
  have hθs : ∀ q : SQ, (q : ℝ × ℝ × ℝ × ℝ).1 ∈ AngStrip := fun q => q.2
  exact (Continuous.div ((cont_gI' h1 hθs h4 h2).sub (cont_tan_half h1 hθs)) (by fun_prop)
    fun q => sin_ne_param h1 hθs q).sub continuous_const

theorem continuous_Lf : Continuous Lf := by unfold Lf; fun_prop

theorem continuousOn_JOf : ContinuousOn JOf SQ := by
  rw [continuousOn_iff_continuous_domRestrict]
  obtain ⟨h1, h2, h3, h4⟩ := coords_SQ
  have hθs : ∀ q : SQ, (q : ℝ × ℝ × ℝ × ℝ).1 ∈ AngStrip := fun q => q.2
  have hM := cont_fMid' h1 hθs h2 h4 (h1.sub h3)
  have hG := cont_gII' h1 hθs h2 h4 (h1.sub h3)
  have hC := cont_C₀' h1 hθs (h3.sub (h1.div_const 2))
  have hS := cont_S₁' h1 hθs (h3.sub (h1.div_const 2))
  have hT := cont_tan_half h1 hθs
  exact (((hM.sub hG).mul (continuous_sin.comp h1)).mul hC).add
    (hS.mul ((((continuous_cos.comp h1).add continuous_const).mul (hM.add hG)).add hT |>.sub
      (continuous_sin.comp h1)))

theorem continuousOn_MIG : ContinuousOn MIG SQ := by
  rw [continuousOn_iff_continuous_domRestrict]
  obtain ⟨h1, h2, h3, h4⟩ := coords_SQ
  obtain ⟨g1, g2, g3, g4⟩ := coords_SQR
  have hθs : ∀ q : SQ, (q : ℝ × ℝ × ℝ × ℝ).1 ∈ AngStrip := fun q => q.2
  have hθs' : ∀ r : SQ × ℝ, (r.1 : ℝ × ℝ × ℝ × ℝ).1 ∈ AngStrip := fun r => r.1.2
  have hT := cont_tan_half g1 hθs'
  have hne : ∀ r : SQ × ℝ, sin (r.1 : ℝ × ℝ × ℝ × ℝ).1 ≠ 0 := fun r => sin_ne_param g1 hθs' r
  have hA : Continuous fun r : SQ × ℝ => yIV r.1 r.2 * sin (r.2 - (r.1 : ℝ × ℝ × ℝ × ℝ).2.1) := by
    have := cont_fIV' g1 hθs' g2 g3 g4 (g1.sub continuous_snd)
    exact ((Continuous.div (this.sub hT) (by fun_prop) hne).sub continuous_const).mul
      (by fun_prop)
  have hB : Continuous fun r : SQ × ℝ => yM r.1 r.2 * sin (r.2 - (r.1 : ℝ × ℝ × ℝ × ℝ).2.1) := by
    have := cont_fMid' g1 hθs' g2 g4 (g1.sub continuous_snd)
    exact ((Continuous.div (this.sub hT) (by fun_prop) hne).sub continuous_const).mul
      (by fun_prop)
  exact (continuous_integral_param (f := fun (q : SQ) t =>
      yIV q t * sin (t - (q : ℝ × ℝ × ℝ × ℝ).2.1)) hA h2 h3).add
    (continuous_integral_param (f := fun (q : SQ) t =>
      yM q t * sin (t - (q : ℝ × ℝ × ℝ × ℝ).2.1)) hB h3 (h1.sub h3))

theorem continuousOn_MRG : ContinuousOn MRG SQ := by
  rw [continuousOn_iff_continuous_domRestrict]
  obtain ⟨h1, h2, h3, h4⟩ := coords_SQ
  obtain ⟨g1, g2, g3, g4⟩ := coords_SQR
  have hθs : ∀ q : SQ, (q : ℝ × ℝ × ℝ × ℝ).1 ∈ AngStrip := fun q => q.2
  have hθs' : ∀ r : SQ × ℝ, (r.1 : ℝ × ℝ × ℝ × ℝ).1 ∈ AngStrip := fun r => r.1.2
  have hT := cont_tan_half g1 hθs'
  have hne : ∀ r : SQ × ℝ, sin (r.1 : ℝ × ℝ × ℝ × ℝ).1 ≠ 0 := fun r => sin_ne_param g1 hθs' r
  have hA : Continuous fun r : SQ × ℝ => yIV r.1 r.2 * cos (r.2 - (r.1 : ℝ × ℝ × ℝ × ℝ).2.1) := by
    have := cont_fIV' g1 hθs' g2 g3 g4 (g1.sub continuous_snd)
    exact ((Continuous.div (this.sub hT) (by fun_prop) hne).sub continuous_const).mul
      (by fun_prop)
  have hB : Continuous fun r : SQ × ℝ => yM r.1 r.2 * cos (r.2 - (r.1 : ℝ × ℝ × ℝ × ℝ).2.1) := by
    have := cont_fMid' g1 hθs' g2 g4 (g1.sub continuous_snd)
    exact ((Continuous.div (this.sub hT) (by fun_prop) hne).sub continuous_const).mul
      (by fun_prop)
  exact ((continuous_integral_param (f := fun (q : SQ) t =>
      yIV q t * cos (t - (q : ℝ × ℝ × ℝ × ℝ).2.1)) hA h2 h3).add
    (continuous_integral_param (f := fun (q : SQ) t =>
      yM q t * cos (t - (q : ℝ × ℝ × ℝ × ℝ).2.1)) hB h3 (h1.sub h3))).sub
    ((cont_fI' h1 hθs h4 h2).sub (cont_tan_half h1 hθs))

theorem continuousOn_MIOf :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => momentIO p.1 p.2.1 p.2.2.1 p.2.2.2) SQ := by
  rw [continuousOn_iff_continuous_domRestrict]
  obtain ⟨h1, h2, h3, h4⟩ := coords_SQ
  obtain ⟨g1, g2, g3, g4⟩ := coords_SQR
  have hθs' : ∀ r : SQ × ℝ, (r.1 : ℝ × ℝ × ℝ × ℝ).1 ∈ AngStrip := fun r => r.1.2
  have hT := cont_tan_half g1 hθs'
  have hne : ∀ r : SQ × ℝ, sin (r.1 : ℝ × ℝ × ℝ × ℝ).1 ≠ 0 := fun r => sin_ne_param g1 hθs' r
  have hA : Continuous fun r : SQ × ℝ =>
      ((gII (r.1 : ℝ × ℝ × ℝ × ℝ).1 (r.1 : ℝ × ℝ × ℝ × ℝ).2.1 (r.1 : ℝ × ℝ × ℝ × ℝ).2.2.2 r.2 -
        tan ((r.1 : ℝ × ℝ × ℝ × ℝ).1 / 2)) / sin (r.1 : ℝ × ℝ × ℝ × ℝ).1 - 1) *
        sin (r.2 - (r.1 : ℝ × ℝ × ℝ × ℝ).2.1) := by
    have := cont_gII' g1 hθs' g2 g4 continuous_snd
    exact ((Continuous.div (this.sub hT) (by fun_prop) hne).sub continuous_const).mul
      (by fun_prop)
  exact continuous_integral_param hA h2 (h1.sub h3)

theorem continuousOn_MROf :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => momentRO p.1 p.2.1 p.2.2.1 p.2.2.2) SQ := by
  rw [continuousOn_iff_continuous_domRestrict]
  obtain ⟨h1, h2, h3, h4⟩ := coords_SQ
  obtain ⟨g1, g2, g3, g4⟩ := coords_SQR
  have hθs : ∀ q : SQ, (q : ℝ × ℝ × ℝ × ℝ).1 ∈ AngStrip := fun q => q.2
  have hθs' : ∀ r : SQ × ℝ, (r.1 : ℝ × ℝ × ℝ × ℝ).1 ∈ AngStrip := fun r => r.1.2
  have hT := cont_tan_half g1 hθs'
  have hne : ∀ r : SQ × ℝ, sin (r.1 : ℝ × ℝ × ℝ × ℝ).1 ≠ 0 := fun r => sin_ne_param g1 hθs' r
  have hA : Continuous fun r : SQ × ℝ =>
      ((gII (r.1 : ℝ × ℝ × ℝ × ℝ).1 (r.1 : ℝ × ℝ × ℝ × ℝ).2.1 (r.1 : ℝ × ℝ × ℝ × ℝ).2.2.2 r.2 -
        tan ((r.1 : ℝ × ℝ × ℝ × ℝ).1 / 2)) / sin (r.1 : ℝ × ℝ × ℝ × ℝ).1 - 1) *
        cos (r.2 - (r.1 : ℝ × ℝ × ℝ × ℝ).2.1) := by
    have := cont_gII' g1 hθs' g2 g4 continuous_snd
    exact ((Continuous.div (this.sub hT) (by fun_prop) hne).sub continuous_const).mul
      (by fun_prop)
  exact (continuous_integral_param hA h2 (h1.sub h3)).sub
    ((cont_fI' h1 hθs h4 h2).sub (cont_tan_half h1 hθs))

/-! ## The split moments agree with `momentI`, `momentR` on the closed triangle -/

theorem armG_split {θ φ ψ lam : ℝ} (hφ : 0 ≤ φ) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ / 2) :
    (∀ t ∈ Icc φ ψ, armG θ φ ψ lam t - 1 = yIV (θ, φ, ψ, lam) t) ∧
    (∀ t ∈ Icc ψ (θ - ψ), armG θ φ ψ lam t - 1 = yM (θ, φ, ψ, lam) t) := by
  constructor
  · intro t ht
    simp only [yIV, armG]
    rcases ht.2.lt_or_eq with h | h
    · rw [fivePhaseArm_of_IV (by linarith [ht.1]) (by linarith) (by linarith [ht.1])]
    · rw [h, fIV_self]
      rcases lt_or_ge φ (θ - ψ) with h' | h'
      · rw [fivePhaseArm_of_mid h' le_rfl]
      · have e : θ - ψ = φ := by linarith
        rw [e, fivePhaseArm_of_le le_rfl, fMid_self]
  · intro t ht
    simp only [yM, armG]
    rcases lt_or_ge φ (θ - t) with h' | h'
    · rw [fivePhaseArm_of_mid h' (by linarith [ht.1])]
    · have e : θ - t = φ := by linarith [ht.2]
      rw [e, fivePhaseArm_of_le le_rfl, fMid_self]

theorem moments_eq_split {θ φ ψ lam : ℝ} (hφ : 0 ≤ φ) (hφψ : φ ≤ ψ) (hψ : ψ ≤ θ / 2)
    (hJ : fIV θ φ ψ lam (θ - φ) = gI θ lam φ) :
    momentI θ φ ψ lam = MIG (θ, φ, ψ, lam) ∧ momentR θ φ ψ lam = MRG (θ, φ, ψ, lam) := by
  have hA : Continuous fun t => armG θ φ ψ lam t := by
    have := continuous_fivePhaseArm hφψ (by linarith) hJ
    unfold armG; fun_prop
  obtain ⟨h1, h2⟩ := armG_split (lam := lam) hφ hφψ hψ
  have hb : ψ ≤ θ - ψ := by linarith
  constructor
  · rw [momentI, ← intervalIntegral.integral_add_adjacent_intervals (b := ψ)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), MIG]
    congr 1
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hφψ] at ht
      simp only [h1 t ht]
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hb] at ht
      simp only [h2 t ht]
  · rw [momentR, ← intervalIntegral.integral_add_adjacent_intervals (b := ψ)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), MRG]
    congr 2
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hφψ] at ht
      simp only [h1 t ht]
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hb] at ht
      simp only [h2 t ht]

end AngledSofa.ObtuseFive
