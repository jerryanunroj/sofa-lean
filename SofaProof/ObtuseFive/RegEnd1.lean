import SofaProof.ObtuseFive.Theta2None1

/-!
# The regularized obtuse system (Section 16.4.1, "The regularized endpoint")

Section 16.4.1: "Rescaling `x = Ly` shows that `R, I/L²` extend analytically to `L = 0` with
values `-su, (v - 1)/2`. They give `u = 0`, `v = 1` with two nonzero pivots."

We work in the coordinates `q = ((θ, L), (φ, λ))`, with `ψ = θ - φ - L`. The obtuse system
`PhiO` at `(θ, φ, θ - φ - L, λ)` consists of
* the junction `jq q = JOf (θ, φ, θ - φ - L, λ)`,
* the sine moment `momentIO = L² · MIreg q` (`momentIO_eq`), where `MIreg` is the rescaled
  integral `∫₀¹ Y(φ + L y) y sc(L y) dy` with `sc x = ∫₀¹ cos (x t) dt`, so `sin x = x sc x`;
* the cosine moment `MRreg q = momentRO (θ, φ, θ - φ - L, λ)`.

The regularized moments `Mreg = (MIreg, MRreg)` are `C¹` on `π/3 < θ < 2π/3`, including
`L ≤ 0`. At `L = 0` they reduce to `((g(φ) - τ)/s - 1)/2` and `-(f(φ) - τ)` (`MIreg_zero`,
`MRreg_zero`), that is to `(v - 1)/2` and `-s u`.

The base point is the three-phase endpoint `b = ((θ₂, 0), (t₂, λ₃))`, `λ₃ = lam3 θ₂ t₂`:
there `f(t₂) = τ` and `g(t₂) = τ + s` (`fI_base`, `gI_base`), so `Mreg b = 0`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ThreePhaseMatch

/-! ## The rescaled sine -/

/-- `sc x = ∫₀¹ cos (x t) dt`, so that `sin x = x sc x`. -/
def scf (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, cos (x * t)

theorem scf_zero : scf 0 = 1 := by simp [scf]

theorem sin_eq_mul_scf (x : ℝ) : sin x = x * scf x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · unfold scf
    rw [intervalIntegral.integral_comp_mul_left (fun t => cos t) hx, mul_zero, mul_one,
      integral_cos, sin_zero, sub_zero, smul_eq_mul]
    field_simp

theorem contDiff_scf : ContDiff ℝ 1 scf := by
  rw [← contDiffOn_univ]
  have hF : ContDiffOn ℝ 1 (fun w : ℝ × ℝ => cos (w.1 * w.2)) (univ ×ˢ univ) :=
    (Real.contDiff_cos.comp (contDiff_fst.mul contDiff_snd)).contDiffOn
  exact contDiffOn_integral_param isOpen_univ hF contDiffOn_const contDiffOn_const

/-! ## The coordinates and the regularized system -/

/-- The normalized phase-II arm `Y = G - 1`. -/
def Yg (θ φ lam t : ℝ) : ℝ := (gII θ φ lam t - tan (θ / 2)) / sin θ - 1

/-- The point `(θ, φ, ψ, λ)` with `ψ = θ - φ - L`. -/
def Pq (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ :=
  (q.1.1, q.2.1, q.1.1 - q.2.1 - q.1.2, q.2.2)

/-- The regularized sine moment `I / L²`. -/
def MIreg (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ∫ y in (0 : ℝ)..1, Yg q.1.1 q.2.1 q.2.2 (q.2.1 + q.1.2 * y) * (y * scf (q.1.2 * y))

/-- The cosine moment `R`. -/
def MRreg (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  momentRO q.1.1 q.2.1 (q.1.1 - q.2.1 - q.1.2) q.2.2

/-- The regularized moments. -/
def Mreg (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ := (MIreg q, MRreg q)

/-- The obtuse junction. -/
def jq (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := JOf (Pq q)

/-- The open set `π/3 < θ < 2π/3`. -/
def UQ : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | q.1.1 ∈ AngW}

theorem isOpen_UQ : IsOpen UQ := isOpen_Ioo.preimage continuous_fst.fst

/-! ## The rescaling identity -/

theorem momentIO_eq (θ φ L lam : ℝ) :
    momentIO θ φ (θ - φ - L) lam = L ^ 2 * MIreg ((θ, L), (φ, lam)) := by
  unfold momentIO
  rw [show θ - (θ - φ - L) = φ + L by ring]
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · have h := intervalIntegral.integral_comp_add_mul
      (fun t => ((gII θ φ lam t - tan (θ / 2)) / sin θ - 1) * sin (t - φ)) hL φ
      (a := 0) (b := 1)
    rw [mul_zero, add_zero, mul_one, smul_eq_mul] at h
    have h2 : (∫ y in (0 : ℝ)..1,
        ((gII θ φ lam (φ + L * y) - tan (θ / 2)) / sin θ - 1) * sin (φ + L * y - φ)) =
        L * MIreg ((θ, L), (φ, lam)) := by
      unfold MIreg Yg
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only
      rw [show φ + L * y - φ = L * y by ring, sin_eq_mul_scf (L * y)]
      ring
    rw [h2] at h
    have : (∫ x in φ..φ + L, ((gII θ φ lam x - tan (θ / 2)) / sin θ - 1) * sin (x - φ)) =
        L * (L * MIreg ((θ, L), (φ, lam))) := by
      rw [h]; field_simp
    rw [this]; ring

/-! ## Smoothness -/

theorem contDiff_Pq : ContDiff ℝ 1 Pq := by
  unfold Pq; fun_prop

theorem mapsTo_Pq : MapsTo Pq UQ SP := fun _ hq => hq

theorem cd_MIreg : ContDiffOn ℝ 1 MIreg UQ := by
  set S' : Set (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) := UQ ×ˢ univ
  have hS' : IsOpen S' := isOpen_UQ.prod isOpen_univ
  have hth : ContDiffOn ℝ 1 (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.1.1.1) S' :=
    (by fun_prop : ContDiff ℝ 1 (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.1.1.1)).contDiffOn
  have hW : ∀ w ∈ S', (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.1.1.1) w ∈ AngW :=
    fun w hw => hw.1
  have hφ : ContDiffOn ℝ 1 (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.1.2.1) S' :=
    (by fun_prop : ContDiff ℝ 1 (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.1.2.1)).contDiffOn
  have hl : ContDiffOn ℝ 1 (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.1.2.2) S' :=
    (by fun_prop : ContDiff ℝ 1 (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.1.2.2)).contDiffOn
  have ht : ContDiffOn ℝ 1 (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.1.2.1 + w.1.1.2 * w.2) S' :=
    (by fun_prop : ContDiff ℝ 1
      (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.1.2.1 + w.1.1.2 * w.2)).contDiffOn
  have hY : ContDiffOn ℝ 1 (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
      Yg w.1.1.1 w.1.2.1 w.1.2.2 (w.1.2.1 + w.1.1.2 * w.2)) S' := by
    unfold Yg
    exact (((cd_gII hS' hth hW hφ hl ht).sub (cd_tan_half hth hW)).div (cd_sin hth)
      fun w hw => (sin_pos_W (hW w hw)).ne').sub contDiffOn_const
  have hsc : ContDiffOn ℝ 1 (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.2 * scf (w.1.1.2 * w.2)) S' :=
    (contDiff_snd.mul (contDiff_scf.comp (by fun_prop))).contDiffOn
  exact contDiffOn_integral_param isOpen_UQ (hY.mul hsc) contDiffOn_const contDiffOn_const

theorem cd_MRreg : ContDiffOn ℝ 1 MRreg UQ := by
  have h : ContDiffOn ℝ 1 ((fun p : ℝ × ℝ × ℝ × ℝ => momentRO p.1 p.2.1 p.2.2.1 p.2.2.2) ∘ Pq)
      UQ := ContDiffOn.comp (t := SP) contDiffOn_MRO contDiff_Pq.contDiffOn mapsTo_Pq
  exact h

theorem cd_jq : ContDiffOn ℝ 1 jq UQ := by
  have h : ContDiffOn ℝ 1 (JOf ∘ Pq) UQ :=
    ContDiffOn.comp (t := SP) contDiffOn_JOf contDiff_Pq.contDiffOn mapsTo_Pq
  exact h

theorem cd_Mreg : ContDiffOn ℝ 1 Mreg UQ := cd_MIreg.prodMk cd_MRreg

/-! ## The system at zero length -/

theorem tau_mul_one_add_cos {θ : ℝ} (hs : sin θ ≠ 0) : tan (θ / 2) * (1 + cos θ) = sin θ := by
  rw [tan_half_eq hs, div_mul_eq_mul_div, div_eq_iff hs]
  nlinarith [sin_sq_add_cos_sq θ]

theorem tau_mul_sin {θ : ℝ} (hs : sin θ ≠ 0) : tan (θ / 2) * sin θ = 1 - cos θ := by
  rw [tan_half_eq hs, div_mul_cancel₀ _ hs]

theorem MIreg_zero (θ φ lam : ℝ) :
    MIreg ((θ, 0), (φ, lam)) = ((gI θ lam φ - tan (θ / 2)) / sin θ - 1) / 2 := by
  unfold MIreg Yg
  simp only [zero_mul, add_zero, scf_zero, mul_one, gII_self]
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

theorem MRreg_zero (θ φ lam : ℝ) :
    MRreg ((θ, 0), (φ, lam)) = -(fI θ lam φ - tan (θ / 2)) := by
  unfold MRreg momentRO
  rw [show θ - (θ - φ - 0) = φ by ring, intervalIntegral.integral_same]
  ring

theorem jq_zero (θ φ lam : ℝ) :
    jq ((θ, 0), (φ, lam)) =
      (fI θ lam φ - gI θ lam φ) * sin θ * C₀ θ (θ / 2 - φ) +
        S₁ θ (θ / 2 - φ) * ((cos θ + 1 / 2) * (fI θ lam φ + gI θ lam φ) + tan (θ / 2) -
          sin θ) := by
  unfold jq JOf Pq
  simp only
  rw [show θ - (θ - φ - 0) = φ by ring, show θ - φ - 0 - θ / 2 = θ / 2 - φ by ring, fMid_self,
    gII_self]

/-- At zero length with `f(φ) = τ` and `g(φ) = τ + s` the junction is `-s Γ`. -/
theorem jq_zero_uv {θ φ lam : ℝ} (hs : sin θ ≠ 0) (hf : fI θ lam φ = tan (θ / 2))
    (hg : gI θ lam φ = tan (θ / 2) + sin θ) :
    jq ((θ, 0), (φ, lam)) =
      -sin θ * (sin θ * C₀ θ (θ / 2 - φ) - (1 - dd θ) * S₁ θ (θ / 2 - φ)) := by
  rw [jq_zero, hf, hg]
  have hτ := tau_mul_one_add_cos hs
  unfold dd
  linear_combination (2 * S₁ θ (θ / 2 - φ)) * hτ

end AngledSofa.ObtuseFive
