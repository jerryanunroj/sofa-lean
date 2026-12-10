import SofaProof.FiveSofa.Clearance

/-!
# The five-phase sofa is a moving sofa (Theorem 10.4.1 with Section 10.6)

For `0 < θ < π / 2` and constants with `FivePhaseSpec θ φ ψ lam`, the five-phase sofa
`K \ N(K)` is a moving sofa (`fivePhaseSofa_isMovingSofa`).  The only input not proved here is
the height bound of Proposition A.5.1, stated as the named hypothesis `FiveHeight`: the core
of the inner-corner path stays below the ceiling.

The proof:

* the cap `K` contains the rectangle `[c_β(0)₁, c_α(θ)₁] × [0, 1]` (`inCap_rect`), whose top
  corners are the contact points `c_β(0)` and `c_α(θ)`;
* the niche boundary `Σ = E_D|[0, ψ] ∪ q|[φ, θ - φ] ∪ E_B|[θ - ψ, θ]` (Proposition 10.6.6) is a
  connected curve in that rectangle (`sigma_inCap`), meets no wedge (Theorem 10.6.4 (d),
  `sigma_not_inWedge`), and hence lies in the sofa;
* every point of the sofa is joined to `Σ` by a segment in the sofa: points to the right of
  `E_B(θ)` or to the left of `E_D(0)` by a segment from that end (Proposition 10.6.6), other
  points by a vertical segment from the point of `Σ` below them.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set MeasureTheory Filter Topology FivePhase

/-- **The height of the five-phase core (Proposition A.5.1)**: the inner corner stays below the
ceiling on the core `[φ, θ - φ]`.  Proposition A.5.1 proves the strict bound `max q₂ < 1` for
the five-phase data of Theorem 10.5.1; this is the only part of the validity of the five-phase
sofa that is not proved in this file. -/
def FiveHeight (θ φ ψ lam : ℝ) : Prop :=
  ∀ t ∈ Icc φ (θ - φ), innerCorner θ (fivePhaseArm θ φ ψ lam) t 1 ≤ 1

/-- Coordinates of a point of a segment (copied from `SofaProof/OnePhase/Connected.lean`). -/
theorem segment_coord' {p q r : EuclideanSpace ℝ (Fin 2)} (hr : r ∈ segment ℝ p q) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ r 0 = a * p 0 + b * q 0 ∧ r 1 = a * p 1 + b * q 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hr
  exact ⟨a, b, ha, hb, hab, by simp, by simp⟩

/-- A point of the plane from its coordinates. -/
def pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

@[simp] theorem pt_zero (x y : ℝ) : pt x y 0 = x := by simp [pt]
@[simp] theorem pt_one (x y : ℝ) : pt x y 1 = y := by simp [pt]

theorem continuous_pt {X Y : ℝ → ℝ} (hX : Continuous X) (hY : Continuous Y) :
    Continuous fun t => pt (X t) (Y t) := by
  unfold pt; fun_prop

namespace Setup

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

-- The `Setup` argument is kept on every lemma so that dot notation `S.foo` works.
set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

/-! ### The cap contains a rectangle -/

theorem Ca1_self : Ca1 θ 𝔣 θ = Y1 θ 𝔣 θ + 𝔣 θ := by simp [Ca1]
theorem Ca2_self : Ca2 θ 𝔣 θ = 1 := by simp [Ca2, Y2_self S.hf]
theorem Cb1_zero : Cb1 θ 𝔣 0 = tan (θ / 2) - 𝔣 θ := by simp [Cb1, Y1_zero]
theorem Cb2_zero : Cb2 θ 𝔣 0 = 1 := by simp [Cb2, Y2_zero]
theorem EB1_self : EB1 θ 𝔣 θ = Ca1 θ 𝔣 θ := by simp [EB1]
theorem EB2_self : EB2 θ 𝔣 θ = 0 := by simp [EB2, S.Ca2_self]
theorem ED1_zero : ED1 θ 𝔣 0 = Cb1 θ 𝔣 0 := by simp [ED1]
theorem ED2_zero : ED2 θ 𝔣 0 = 0 := by simp [ED2, S.Cb2_zero]
theorem Cb1_zero_eq : Cb1 θ 𝔣 0 = Mid θ 𝔣 - Ca1 θ 𝔣 θ := by rw [Cb1_eq S.hf, sub_zero]

/-- The cap is at least as wide as it is high: `c_β(0)₁ ≤ c_α(θ)₁`. -/
theorem Cb1_le_Ca1 : Cb1 θ 𝔣 0 ≤ Ca1 θ 𝔣 θ := by
  have hs := S.hs
  set M := 𝔣 θ
  have hm : MonotoneOn (fun t => Y1 θ 𝔣 t - M * (sin (θ - t) - sin t) / sin θ) (Icc 0 θ) := by
    refine monotoneOn_Icc_of_deriv (f' := fun t =>
        -(𝔣 (θ - t) * cos (θ - t) + 𝔣 t * cos t) / sin θ - M * (-cos (θ - t) - cos t) / sin θ)
      (Continuous.continuousOn ?_) (fun t _ => ?_) fun t ht => ?_
    · have := continuous_Y1 (θ := θ) S.hf; fun_prop
    · exact (hasDerivAt_Y1 S.hf t).sub ((((hasDerivAt_sin (θ - t)).comp_const_sub θ t).sub
        (hasDerivAt_sin t)).const_mul M |>.div_const _) |>.congr_deriv (by ring)
    · have ht' := Ioo_subset_Icc_self ht
      have h1 := S.strictMonoOn_arm.monotoneOn ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
        ⟨S.h0.le, le_rfl⟩ (by linarith [ht'.1] : θ - t ≤ θ)
      have h2 := S.strictMonoOn_arm.monotoneOn ht' ⟨S.h0.le, le_rfl⟩ ht'.2
      have c1 := (cos_sub_pos_of_mem S.h0 S.h1 ht').le
      have c2 := (cos_pos_of_mem S.h0 S.h1 ht').le
      have : 0 ≤ (M - 𝔣 (θ - t)) * cos (θ - t) + (M - 𝔣 t) * cos t := by
        have := mul_nonneg (sub_nonneg.mpr h1) c1
        have := mul_nonneg (sub_nonneg.mpr h2) c2
        linarith
      have e : -(𝔣 (θ - t) * cos (θ - t) + 𝔣 t * cos t) / sin θ -
          M * (-cos (θ - t) - cos t) / sin θ =
          ((M - 𝔣 (θ - t)) * cos (θ - t) + (M - 𝔣 t) * cos t) / sin θ := by ring
      rw [e]; positivity
  have := hm ⟨le_rfl, S.h0.le⟩ ⟨S.h0.le, le_rfl⟩ S.h0.le
  simp only [sub_zero, sub_self, sin_zero, Y1_zero] at this
  rw [S.Cb1_zero, S.Ca1_self]
  have e : M * sin θ / sin θ = M := by rw [mul_div_assoc, div_self hs.ne', mul_one]
  have e' : M * (0 - sin θ) / sin θ = -M := by
    rw [zero_sub, mul_neg, neg_div, mul_div_assoc, div_self hs.ne', mul_one]
  rw [e, e'] at this
  linarith

theorem inCap_Ca_self : InCap θ 𝔣 (Ca1 θ 𝔣 θ) (Ca2 θ 𝔣 θ) := by
  have hθπ : θ < π := by linarith [S.h1, pi_pos]
  have ha : ∀ t ∈ Icc 0 θ, aval θ 𝔣 t (Ca1 θ 𝔣 θ) (Ca2 θ 𝔣 θ) ≤ 0 := fun t ht => by
    have := S.avalCa_le t ht.2 fun r hr => mul_nonpos_of_nonneg_of_nonpos
      (S.rhoA_nonneg ⟨ht.1.trans hr.1, hr.2⟩)
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hr.1]) (by linarith [hr.2, ht.1]))
    rwa [aval_Ca_self] at this
  rw [S.Ca2_self] at ha ⊢
  refine ⟨zero_le_one, le_rfl, fun t ht => ⟨ha t ht, ?_⟩⟩
  rw [bval_eq_aval S.hf, ← S.Cb1_zero_eq]
  have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact (aval_le_aval S.h0 S.h1 ht' S.Cb1_le_Ca1 le_rfl).trans (ha _ ht')

theorem inCap_Cb_zero : InCap θ 𝔣 (Cb1 θ 𝔣 0) (Cb2 θ 𝔣 0) := by
  have h := S.inCap_Ca_self
  rw [S.Ca2_self] at h
  rw [S.Cb2_zero]
  refine ⟨zero_le_one, le_rfl, fun t ht => ⟨?_, ?_⟩⟩
  · exact (aval_le_aval S.h0 S.h1 ht S.Cb1_le_Ca1 le_rfl).trans (h.2.2 t ht).1
  · have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [bval_eq_aval S.hf, S.Cb1_zero_eq, sub_sub_cancel]
    exact (h.2.2 (θ - t) ht').1

/-- The rectangle `[c_β(0)₁, c_α(θ)₁] × [0, 1]` lies in the cap. -/
theorem inCap_rect {x y : ℝ} (hx : x ∈ Icc (Cb1 θ 𝔣 0) (Ca1 θ 𝔣 θ)) (hy : y ∈ Icc 0 1) :
    InCap θ 𝔣 x y := by
  have hA := S.inCap_Cb_zero
  have hB := S.inCap_Ca_self
  rw [S.Cb2_zero] at hA
  rw [S.Ca2_self] at hB
  refine inCap_down S.h0 S.h1 hy.1 hy.2 ?_
  rcases eq_or_lt_of_le S.Cb1_le_Ca1 with e | e
  · have : x = Cb1 θ 𝔣 0 := le_antisymm (hx.2.trans e.symm.le) hx.1
    rw [this]; exact hA
  · set D := Ca1 θ 𝔣 θ - Cb1 θ 𝔣 0
    have hD : 0 < D := sub_pos.mpr e
    have h := inCap_combo (a := (Ca1 θ 𝔣 θ - x) / D) (b := (x - Cb1 θ 𝔣 0) / D)
      (div_nonneg (by linarith [hx.2]) hD.le) (div_nonneg (by linarith [hx.1]) hD.le)
      (by field_simp; ring) hA hB
    have e1 : (Ca1 θ 𝔣 θ - x) / D * Cb1 θ 𝔣 0 + (x - Cb1 θ 𝔣 0) / D * Ca1 θ 𝔣 θ = x := by
      field_simp; ring
    have e2 : (Ca1 θ 𝔣 θ - x) / D * 1 + (x - Cb1 θ 𝔣 0) / D * 1 = 1 := by
      field_simp; ring
    rwa [e1, e2] at h

/-! ### The niche boundary `Σ` -/

theorem Q2_le_one (hH : FiveHeight θ φ ψ lam) {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) : Q2 θ 𝔣 x ≤ 1 := by
  have := hH x hx
  rwa [innerCorner_snd] at this

theorem mem_T' : θ - ψ ∈ Icc (θ - ψ) θ := ⟨le_rfl, S.θψ_le⟩

theorem EB1_mono {x : ℝ} (hx : x ∈ Icc (θ - ψ) θ) :
    EB1 θ 𝔣 (θ - ψ) ≤ EB1 θ 𝔣 x ∧ EB1 θ 𝔣 x ≤ EB1 θ 𝔣 θ :=
  ⟨S.EB1_le hx.1 S.mem_T.1 hx.2 fun _ hr => S.rhoA_le_one ⟨hr.1, hr.2.trans hx.2⟩,
    S.EB1_le hx.2 (S.mem_T.1.trans hx.1) le_rfl fun _ hr => S.rhoA_le_one
      ⟨hx.1.trans hr.1, hr.2⟩⟩

theorem EB2_mono {x : ℝ} (hx : x ∈ Icc (θ - ψ) θ) :
    EB2 θ 𝔣 θ ≤ EB2 θ 𝔣 x ∧ EB2 θ 𝔣 x ≤ EB2 θ 𝔣 (θ - ψ) :=
  ⟨S.EB2_le hx.2 (S.mem_T.1.trans hx.1) le_rfl fun _ hr => S.rhoA_le_one
      ⟨hx.1.trans hr.1, hr.2⟩,
    S.EB2_le hx.1 S.mem_T.1 hx.2 fun _ hr => S.rhoA_le_one ⟨hr.1, hr.2.trans hx.2⟩⟩

/-- The inner corner moves left: `q₁' = -G cos (θ - t) - F cos t < 0`. -/
theorem Q1_anti : AntitoneOn (Q1 θ 𝔣) (Icc 0 θ) :=
  antitoneOn_Icc_of_deriv (continuous_Q1 S.hf).continuousOn
    (fun t _ => hasDerivAt_Q1 S.hs.ne' S.hf t) fun t ht => by
      have ht' := Ioo_subset_Icc_self ht
      have := mul_pos (S.Ga_pos ht') (cos_sub_pos_of_mem S.h0 S.h1 ht')
      have := mul_pos (S.Fa_pos ht') (cos_pos_of_mem S.h0 S.h1 ht')
      linarith

/-- The core lies above the floor: `q₂` is concave on the core, with equal end values
`q₂(φ) = q₂(θ - φ) = E_B(θ - ψ)₂ ≥ E_B(θ)₂ = 0`. -/
theorem Q2_nonneg {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) : 0 ≤ Q2 θ 𝔣 x := by
  have hmin := min_le_of_sign_once (h := Q2 θ 𝔣)
    (h' := fun t => Ga θ 𝔣 t * sin (θ - t) - Fa θ 𝔣 t * sin t)
    (continuous_Q2 S.hf).continuousOn (fun t _ => hasDerivAt_Q2 S.hs.ne' S.hf t) ?_ hx
  · rw [Q2_sub S.hs.ne' S.hf, min_self, S.match2] at hmin
    have := (S.EB2_mono S.mem_T').1
    rw [S.EB2_self] at this
    linarith
  intro y z hy hz hyz hneg
  have hy' : y ∈ Icc 0 θ := ⟨by linarith [hy.1, S.φpos], by linarith [hy.2, S.φpos]⟩
  have hz' : z ∈ Icc 0 θ := ⟨by linarith [hz.1, S.φpos], by linarith [hz.2, S.φpos]⟩
  have hG := S.Ga_le hy' hz' hyz
  have hF := S.Fa_le hy' hz' hyz
  have hG0 := S.Ga_pos hz'
  have hF0 := S.Fa_pos hy'
  have s1 : sin (θ - z) ≤ sin (θ - y) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [hz'.2, pi_pos]) (by linarith [hy'.1, S.h1])
      (by linarith)
  have s2 : sin y ≤ sin z :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [hy'.1, pi_pos]) (by linarith [hz'.2, S.h1])
      hyz
  have s3 := sin_sub_nonneg_of_mem S.h0 S.h1 hz'
  have s4 := sin_nonneg_of_mem S.h0 S.h1 hy'
  have : Ga θ 𝔣 z * sin (θ - z) ≤ Ga θ 𝔣 y * sin (θ - y) := mul_le_mul hG s1 s3 (by linarith)
  have : Fa θ 𝔣 y * sin y ≤ Fa θ 𝔣 z * sin z := mul_le_mul hF s2 s4 (by linarith)
  linarith

theorem xL_le_Q1 {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) :
    Cb1 θ 𝔣 0 ≤ Q1 θ 𝔣 x ∧ Q1 θ 𝔣 x ≤ Ca1 θ 𝔣 θ := by
  have hx' : x ∈ Icc 0 θ := ⟨by linarith [hx.1, S.φpos], by linarith [hx.2, S.φpos]⟩
  have h1 := S.Q1_anti S.mem_φ hx' hx.1
  have h2 := S.Q1_anti hx' ⟨by linarith [S.φθ], by linarith [S.φpos]⟩ hx.2
  have hE := (S.EB1_mono S.mem_T').2
  rw [Q1_sub S.hs.ne' S.hf] at h2
  rw [S.EB1_self, ← S.match1] at hE
  rw [S.Cb1_zero_eq]
  constructor <;> linarith

theorem sigma_EB_inCap (hH : FiveHeight θ φ ψ lam) {x : ℝ} (hx : x ∈ Icc (θ - ψ) θ) :
    InCap θ 𝔣 (EB1 θ 𝔣 x) (EB2 θ 𝔣 x) := by
  obtain ⟨h1, h2⟩ := S.EB1_mono hx
  obtain ⟨h3, h4⟩ := S.EB2_mono hx
  have hq := S.xL_le_Q1 ⟨le_rfl, S.φ_lt_θφ.le⟩
  have hQ := S.Q2_le_one hH ⟨le_rfl, S.φ_lt_θφ.le⟩
  rw [S.EB1_self] at h2
  rw [S.EB2_self] at h3
  rw [← S.match1] at h1
  rw [← S.match2] at h4
  exact S.inCap_rect ⟨by linarith [hq.1], h2⟩ ⟨h3, by linarith⟩

theorem sigma_Q_inCap (hH : FiveHeight θ φ ψ lam) {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) : InCap θ 𝔣 (Q1 θ 𝔣 x) (Q2 θ 𝔣 x) :=
  S.inCap_rect (S.xL_le_Q1 hx) ⟨S.Q2_nonneg hx, S.Q2_le_one hH hx⟩

theorem sigma_ED_inCap (hH : FiveHeight θ φ ψ lam) {x : ℝ} (hx : x ∈ Icc 0 ψ) : InCap θ 𝔣 (ED1 θ 𝔣 x) (ED2 θ 𝔣 x) := by
  have hx' : θ - x ∈ Icc (θ - ψ) θ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := S.sigma_EB_inCap hH hx'
  have hb := (S.EB1_mono hx').2
  have hq := S.xL_le_Q1 ⟨le_rfl, S.φ_lt_θφ.le⟩
  have h1 := (S.EB1_mono hx').1
  rw [← S.match1] at h1
  rw [S.EB1_self] at hb
  rw [ED1_eq S.hf, ED2_eq S.hf]
  refine S.inCap_rect ⟨?_, ?_⟩ ⟨h.1, h.2.1⟩
  · rw [S.Cb1_zero_eq]; linarith
  · rw [S.Cb1_zero_eq] at hq; linarith [hq.1]

/-- The niche boundary `Σ` (Proposition 10.6.6). -/
def sigma (θ φ ψ lam : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ((fun x => pt (ED1 θ (fivePhaseArm θ φ ψ lam) x) (ED2 θ (fivePhaseArm θ φ ψ lam) x)) ''
      Icc 0 ψ ∪
    (fun x => pt (Q1 θ (fivePhaseArm θ φ ψ lam) x) (Q2 θ (fivePhaseArm θ φ ψ lam) x)) ''
      Icc φ (θ - φ)) ∪
  (fun x => pt (EB1 θ (fivePhaseArm θ φ ψ lam) x) (EB2 θ (fivePhaseArm θ φ ψ lam) x)) ''
    Icc (θ - ψ) θ

theorem sigma_not_inWedge {σ : EuclideanSpace ℝ (Fin 2)} (hσ : σ ∈ sigma θ φ ψ lam) {t : ℝ}
    (ht : t ∈ Icc 0 θ) : ¬ InWedge θ 𝔣 t (σ 0) (σ 1) := by
  rcases hσ with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · simp only [pt_zero, pt_one]; exact S.not_inWedge_ED hx ht
  · simp only [pt_zero, pt_one]; exact S.not_inWedge_Q hx ht
  · simp only [pt_zero, pt_one]; exact S.not_inWedge_EB hx ht

theorem sigma_inCap (hH : FiveHeight θ φ ψ lam) {σ : EuclideanSpace ℝ (Fin 2)} (hσ : σ ∈ sigma θ φ ψ lam) :
    InCap θ 𝔣 (σ 0) (σ 1) := by
  rcases hσ with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · simp only [pt_zero, pt_one]; exact S.sigma_ED_inCap hH hx
  · simp only [pt_zero, pt_one]; exact S.sigma_Q_inCap hH hx
  · simp only [pt_zero, pt_one]; exact S.sigma_EB_inCap hH hx

theorem isPreconnected_sigma : IsPreconnected (sigma θ φ ψ lam) := by
  have hD : IsPreconnected ((fun x => pt (ED1 θ 𝔣 x) (ED2 θ 𝔣 x)) '' Icc 0 ψ) :=
    isPreconnected_Icc.image _
      (continuous_pt (continuous_ED1 S.hf) (continuous_ED2 S.hf)).continuousOn
  have hQ : IsPreconnected ((fun x => pt (Q1 θ 𝔣 x) (Q2 θ 𝔣 x)) '' Icc φ (θ - φ)) :=
    isPreconnected_Icc.image _
      (continuous_pt (continuous_Q1 S.hf) (continuous_Q2 S.hf)).continuousOn
  have hB : IsPreconnected ((fun x => pt (EB1 θ 𝔣 x) (EB2 θ 𝔣 x)) '' Icc (θ - ψ) θ) :=
    isPreconnected_Icc.image _
      (continuous_pt (continuous_EB1 S.hf) (continuous_EB2 S.hf)).continuousOn
  have hDQ : pt (ED1 θ 𝔣 ψ) (ED2 θ 𝔣 ψ) = pt (Q1 θ 𝔣 (θ - φ)) (Q2 θ 𝔣 (θ - φ)) := by
    rw [ED1_eq S.hf, ED2_eq S.hf, ← S.match1, ← S.match2, Q1_sub S.hs.ne' S.hf,
      Q2_sub S.hs.ne' S.hf]
  have hQB : pt (Q1 θ 𝔣 φ) (Q2 θ 𝔣 φ) = pt (EB1 θ 𝔣 (θ - ψ)) (EB2 θ 𝔣 (θ - ψ)) := by
    rw [S.match1, S.match2]
  have m1 : pt (ED1 θ 𝔣 ψ) (ED2 θ 𝔣 ψ) ∈ (fun x => pt (ED1 θ 𝔣 x) (ED2 θ 𝔣 x)) '' Icc 0 ψ :=
    ⟨ψ, ⟨by linarith [S.φpos, S.φψ], le_rfl⟩, rfl⟩
  have m2 : pt (ED1 θ 𝔣 ψ) (ED2 θ 𝔣 ψ) ∈ (fun x => pt (Q1 θ 𝔣 x) (Q2 θ 𝔣 x)) '' Icc φ (θ - φ) :=
    ⟨θ - φ, ⟨S.φ_lt_θφ.le, le_rfl⟩, hDQ.symm⟩
  have m3 : pt (Q1 θ 𝔣 φ) (Q2 θ 𝔣 φ) ∈ (fun x => pt (Q1 θ 𝔣 x) (Q2 θ 𝔣 x)) '' Icc φ (θ - φ) :=
    ⟨φ, ⟨le_rfl, S.φ_lt_θφ.le⟩, rfl⟩
  have m4 : pt (Q1 θ 𝔣 φ) (Q2 θ 𝔣 φ) ∈
      (fun x => pt (EB1 θ 𝔣 x) (EB2 θ 𝔣 x)) '' Icc (θ - ψ) θ :=
    ⟨θ - ψ, S.mem_T', hQB.symm⟩
  exact (hD.union _ m1 m2 hQ).union _ (Or.inr m3) m4 hB

/-! ### Connectedness -/

theorem mem_sofa_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ fivePhaseSofa θ φ ψ lam ↔
      InCap θ 𝔣 (p 0) (p 1) ∧ ∀ t ∈ Icc 0 θ, ¬ InWedge θ 𝔣 t (p 0) (p 1) :=
  mem_sofaOfArm_iff' S.h0 S.hs.ne' S.hf p

theorem sigma_sub (hH : FiveHeight θ φ ψ lam) : sigma θ φ ψ lam ⊆ fivePhaseSofa θ φ ψ lam := fun σ hσ =>
  (S.mem_sofa_iff σ).mpr ⟨S.sigma_inCap hH hσ, fun _ ht => S.sigma_not_inWedge hσ ht⟩

/-- **The five-phase sofa is connected** (given the height bound of Proposition A.5.1). -/
theorem isConnected_sofa (hH : FiveHeight θ φ ψ lam) : IsConnected (fivePhaseSofa θ φ ψ lam) := by
  have hmem := S.mem_sofa_iff
  have hSig := S.sigma_sub hH
  set σ₀ := pt (Q1 θ 𝔣 φ) (Q2 θ 𝔣 φ)
  have hσ₀ : σ₀ ∈ sigma θ φ ψ lam := Or.inl (Or.inr ⟨φ, ⟨le_rfl, S.φ_lt_θφ.le⟩, rfl⟩)
  refine ⟨⟨σ₀, hSig hσ₀⟩, isPreconnected_of_forall σ₀ fun p hp => ?_⟩
  have hp' := (hmem p).mp hp
  -- a segment from a point of `Σ`, all of whose points avoid the wedges, lies in the sofa
  have hunion : ∀ σ ∈ sigma θ φ ψ lam, (∀ r ∈ segment ℝ σ p, ∀ t ∈ Icc 0 θ,
      ¬ InWedge θ 𝔣 t (r 0) (r 1)) →
      ∃ u, u ⊆ fivePhaseSofa θ φ ψ lam ∧ σ₀ ∈ u ∧ p ∈ u ∧ IsPreconnected u := fun σ hσ hw =>
    ⟨sigma θ φ ψ lam ∪ segment ℝ σ p,
      union_subset hSig fun r hr => (hmem r).mpr
        ⟨(convex_cap θ 𝔣).segment_subset (S.sigma_inCap hH hσ) hp'.1 hr, hw r hr⟩,
      Or.inl hσ₀, Or.inr (right_mem_segment ℝ _ _),
      (S.isPreconnected_sigma).union σ hσ (left_mem_segment ℝ _ _)
        (convex_segment _ _).isPreconnected⟩
  -- a vertical segment up from a point of `Σ`
  have hvert : ∀ σ ∈ sigma θ φ ψ lam, σ 0 = p 0 → σ 1 ≤ p 1 →
      ∃ u, u ⊆ fivePhaseSofa θ φ ψ lam ∧ σ₀ ∈ u ∧ p ∈ u ∧ IsPreconnected u :=
    fun σ hσ h0 h1 => hunion σ hσ fun r hr t ht => by
      obtain ⟨a, b, ha, hb, hab, e0, e1⟩ := segment_coord' hr
      have e0' : r 0 = σ 0 := by rw [e0, ← h0]; linear_combination (σ 0) * hab
      have e1' : r 1 = σ 1 + b * (p 1 - σ 1) := by rw [e1]; linear_combination (σ 1) * hab
      rw [e0', e1']
      exact not_inWedge_up S.h0 S.h1 ht (mul_nonneg hb (by linarith))
        (S.sigma_not_inWedge hσ ht)
  have hθ : θ ∈ Icc (θ - ψ) θ := ⟨by linarith [S.φpos, S.φψ], le_rfl⟩
  have h0ψ : (0 : ℝ) ∈ Icc 0 ψ := ⟨le_rfl, by linarith [S.φpos, S.φψ]⟩
  rcases le_total (EB1 θ 𝔣 θ) (p 0) with hR | hR
  · -- to the right of `E_B(θ)`
    refine hunion _ (Or.inr ⟨θ, hθ, rfl⟩) fun r hr t ht => ?_
    obtain ⟨a, b, ha, hb, hab, e0, e1⟩ := segment_coord' hr
    simp only [pt_zero, pt_one, S.EB2_self] at e0 e1
    refine S.not_inWedge_of_ge_EB hθ ht ?_ ?_
    · have := mul_nonneg hb (sub_nonneg.mpr hR)
      rw [e0, show a = 1 - b by linarith]; nlinarith
    · rw [e1, S.EB2_self]; nlinarith [hp'.1.1]
  rcases le_total (p 0) (ED1 θ 𝔣 0) with hL | hL
  · -- to the left of `E_D(0)`
    refine hunion _ (Or.inl (Or.inl ⟨0, h0ψ, rfl⟩)) fun r hr t ht => ?_
    obtain ⟨a, b, ha, hb, hab, e0, e1⟩ := segment_coord' hr
    simp only [pt_zero, pt_one, S.ED2_zero] at e0 e1
    refine S.not_inWedge_of_le_ED h0ψ ht ?_ ?_
    · have := mul_nonneg hb (sub_nonneg.mpr hL)
      rw [e0, show a = 1 - b by linarith]; nlinarith
    · rw [e1, S.ED2_zero]; nlinarith [hp'.1.1]
  -- above a point of `Σ`
  have hcore := S.xL_le_Q1 ⟨le_rfl, S.φ_lt_θφ.le⟩
  have hDQ : ED1 θ 𝔣 ψ = Q1 θ 𝔣 (θ - φ) := by
    rw [ED1_eq S.hf, ← S.match1, Q1_sub S.hs.ne' S.hf]
  rcases le_total (p 0) (Q1 θ 𝔣 (θ - φ)) with hA | hA
  · -- above the tail `E_D`
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc (by linarith [S.φpos, S.φψ] : (0 : ℝ) ≤ ψ)
      (continuous_ED1 S.hf).continuousOn ⟨hL, hDQ ▸ hA⟩
    refine hvert _ (Or.inl (Or.inl ⟨x, hx, rfl⟩)) (by simp [hxe]) ?_
    simp only [pt_one]
    by_contra hlt
    have hx' : x ∈ Icc 0 θ := ⟨hx.1, by linarith [hx.2, S.ψθ, S.h0]⟩
    exact hp'.2 x hx' (hxe ▸ inWedge_below_ED S.h0 S.h1 hx' (S.tau_lt_arm_sub hx')
      (not_le.mp hlt))
  rcases le_total (p 0) (Q1 θ 𝔣 φ) with hB | hB
  · -- above the core
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc' S.φ_lt_θφ.le
      (continuous_Q1 S.hf).continuousOn ⟨hA, hB⟩
    refine hvert _ (Or.inl (Or.inr ⟨x, hx, rfl⟩)) (by simp [hxe]) ?_
    simp only [pt_one]
    by_contra hlt
    have hx' : x ∈ Icc 0 θ := ⟨by linarith [hx.1, S.φpos], by linarith [hx.2, S.φpos]⟩
    exact hp'.2 x hx' (hxe ▸ inWedge_below_Q S.h0 S.h1 hx' (not_le.mp hlt))
  · -- above the tail `E_B`
    rw [S.match1] at hB
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc S.θψ_le
      (continuous_EB1 S.hf).continuousOn ⟨hB, hR⟩
    refine hvert _ (Or.inr ⟨x, hx, rfl⟩) (by simp [hxe]) ?_
    simp only [pt_one]
    by_contra hlt
    have hx' : x ∈ Icc 0 θ := ⟨S.mem_T.1.trans hx.1, hx.2⟩
    exact hp'.2 x hx' (hxe ▸ inWedge_below_EB S.h0 S.h1 hx' (S.tau_lt_arm hx')
      (not_le.mp hlt))

theorem continuousOn_pathOfArm : ContinuousOn (pathOfArm θ 𝔣) (Icc 0 θ) := by
  have hY1 := continuous_Y1 (θ := θ) S.hf
  have hY2 := continuous_Y2 (θ := θ) S.hf
  have e : pathOfArm θ 𝔣 = fun t =>
      !₂[Y1 θ 𝔣 t * cos (-t) - Y2 θ 𝔣 t * sin (-t), Y1 θ 𝔣 t * sin (-t) + Y2 θ 𝔣 t * cos (-t)] -
        !₂[tan (θ / 2), 1] := by
    funext t
    have : outerCorner θ 𝔣 t = !₂[Y1 θ 𝔣 t, Y2 θ 𝔣 t] := by
      ext i; fin_cases i <;> rfl
    rw [pathOfArm, this, rotation_apply_coord, Real.Angle.cos_coe, Real.Angle.sin_coe]
  rw [e]
  exact Continuous.continuousOn (by fun_prop)

end Setup

/-- **Theorem 10.4.1 with the validity conditions of Section 10.6**: for `0 < θ < π / 2` and
constants `(φ, ψ, λ)` satisfying the five-phase specification (Definition 10.2.1 and the
matching equations of Definition 10.2.3), the five-phase sofa is a moving sofa, given the height
bound of Proposition A.5.1 (`FiveHeight`). -/
theorem fivePhaseSofa_isMovingSofa {θ φ ψ lam : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2)
    (hspec : FivePhaseSpec θ φ ψ lam) (hH : FiveHeight θ φ ψ lam) :
    ∃ m, IsMovingSofa θ (fivePhaseSofa θ φ ψ lam) m :=
  let S : Setup θ φ ψ lam := ⟨h0, h1, hspec⟩
  isMovingSofa_sofaOfArm h0.le S.continuousOn_pathOfArm (S.isConnected_sofa hH)

end FiveSofa

end AngledSofa
