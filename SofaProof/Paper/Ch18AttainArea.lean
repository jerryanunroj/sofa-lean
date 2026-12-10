import SofaProof.Paper.Ch18AttainMem
import SofaProof.Teardrop.AreaVolume

/-!
# Corollary 18.7.1, part 6: the area of the body bounded by `Γ_{d*}`

For `π/2 < θ < π`, `0 < ε < γ` and `ϰ = γ − ε`, the convex body `bodyK θ ε` bounded by the
curve `Γ_{d*}` of Section 18.4 has area `Q*_II(θ, ε)` (`volume_bodyK`).

The proof slices horizontally. For `|y| < ½` the slice at height `y` is `[xL(y), xR(y)]`
(`slice_eqK`), where:

* `xR(y)` is the point of `C` (for `y ≤ C(ϰ)₂`) or of `A` (for `A(0)₂ ≤ y ≤ A(ϰ)₂`) at height
  `y`, or the point of the segment `[A(ϰ), P⁺] ⊂ Π⁺` (for `y ≥ A(ϰ)₂`);
* `xL(y)` is the point of the slide `[P⁻, q(ϰ)] ⊂ Π⁻` (for `y ≤ q(ϰ)₂`) or of the corner path
  `q` at height `y`.

The substitutions `y = C₂(u)`, `y = A₂(u)`, `y = q₂(u)` turn the slice integral into the
boundary integral `∮ x dy`. On the three arcs the contact relations (Proposition 18.5.1(c))
make the integrand `(ϱ_A + ϱ_C)/2` plus an exact derivative. The two segments are trapezoids.
The boundary values (Proposition 18.5.1(b)) then give
`½ ∫₀^ϰ (ϱ_A + ϱ_C) + ℓ_ε = Q*_II(θ, ε)` (Proposition 18.5.1(f), `QstarII_eq_integral`).
-/

noncomputable section

namespace AngledSofa.Obtuse.Attain

open Real Set PartialQ MeasureTheory
open Teardrop (volume_eq_lintegral_slices setIntegral_Icc_eq mem_of_horizontal)

set_option linter.unusedSectionVars false

/-- The point at height `y` of the line `α x + β y = c`. -/
def lineK (α β c y : ℝ) : ℝ := (c - β * y) / α

theorem lineK_eq {α β c x y : ℝ} (hα : α ≠ 0) (hl : α * x + β * y = c) : lineK α β c y = x := by
  unfold lineK; rw [div_eq_iff hα]; linarith

theorem continuous_lineK (α β c : ℝ) : Continuous (lineK α β c) := by unfold lineK; fun_prop

/-- The integral of the affine function `lineK` is a trapezoid. -/
theorem integral_lineK {α β c : ℝ} (hα : α ≠ 0) (a b : ℝ) :
    ∫ y in a..b, lineK α β c y = (b - a) * (lineK α β c a + lineK α β c b) / 2 := by
  have hF : ∀ y, HasDerivAt (fun y => (c * y - β * (y ^ 2 / 2)) / α) (lineK α β c y) y := by
    intro y
    have := ((((hasDerivAt_id y).const_mul c).sub
      (((hasDerivAt_pow 2 y).div_const 2).const_mul β)).div_const α)
    refine this.congr_deriv ?_
    simp only [lineK, mul_one]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y)
    ((continuous_lineK α β c).intervalIntegrable _ _)]
  unfold lineK; field_simp; ring

/-- A convex set containing two points of the line `α x + β y = c` at different heights contains
the points of the line between them. -/
theorem mem_of_line {S : Set ℝ²} (hS : Convex ℝ S) {a b : ℝ²} (ha : a ∈ S) (hb : b ∈ S)
    {α β c : ℝ} (hα : α ≠ 0) (hla : α * a 0 + β * a 1 = c) (hlb : α * b 0 + β * b 1 = c)
    (hab : a 1 < b 1) {y : ℝ} (hy : y ∈ Icc (a 1) (b 1)) : !₂[lineK α β c y, y] ∈ S := by
  have hd : 0 < b 1 - a 1 := by linarith
  set s := (y - a 1) / (b 1 - a 1) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith [hy.1]) hd.le
  have hs1 : s ≤ 1 := (div_le_one hd).2 (by linarith [hy.2])
  have hmem := hS ha hb (by linarith : (0 : ℝ) ≤ 1 - s) hs0 (by ring)
  have h1 : (1 - s) * a 1 + s * b 1 = y := by rw [hs]; field_simp; ring
  convert hmem using 1
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [lineK, div_eq_iff hα]
    linear_combination (-(1 - s)) * hla - s * hlb + β * h1
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact h1.symm

/-! ## The slices -/

/-- The parameter on `A` at height `y`. -/
def uAK (θ ε y : ℝ) : ℝ := Function.invFunOn (Ay θ ε) (Icc 0 (kap θ ε)) y
/-- The parameter on `C` at height `y`. -/
def uCK (θ ε y : ℝ) : ℝ := Function.invFunOn (Cy θ ε) (Icc 0 (kap θ ε)) y
/-- The parameter on `q` at height `y`. -/
def uqK (θ ε y : ℝ) : ℝ := Function.invFunOn (qsy θ ε) (Icc 0 (kap θ ε)) y

/-- The right end of the slice at height `y`: on `C`, on `A`, or on `[A(ϰ), P⁺] ⊂ Π⁺`. -/
def xRK (θ ε y : ℝ) : ℝ :=
  if y ≤ Cy θ ε (kap θ ε) then Cx θ ε (uCK θ ε y)
  else if y ≤ Ay θ ε (kap θ ε) then Ax θ ε (uAK θ ε y)
  else lineK (sin ε) (cos ε) (cos ε / 2) y

/-- The left end of the slice at height `y`: on the slide `[P⁻, q(ϰ)] ⊂ Π⁻`, or on `q`. -/
def xLK (θ ε y : ℝ) : ℝ :=
  if y ≤ qsy θ ε (kap θ ε) then lineK (sin ε) (cos ε) (cos ε / 2 - 1) y
  else qsx θ ε (uqK θ ε y)

variable {θ ε : ℝ}

namespace Std

variable (h : Std θ ε)
include h

theorem sin_eps_pos : 0 < sin ε :=
  sin_pos_of_pos_of_lt_pi h.hε0 (by linarith [h.hε1, h.h0, pi_pos])

theorem cos_eps_pos : 0 < cos ε :=
  cos_pos_of_mem_Ioo ⟨by linarith [h.hε0, pi_pos], by linarith [h.hε1, h.h0]⟩

theorem pA_mem {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) : pA θ ε u ∈ bodyK θ ε :=
  subset_convexHull ℝ _ (Or.inl (Or.inl (Or.inl ⟨u, hu, rfl⟩)))
theorem pC_mem {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) : pC θ ε u ∈ bodyK θ ε :=
  subset_convexHull ℝ _ (Or.inl (Or.inl (Or.inr ⟨u, hu, rfl⟩)))
theorem pq_mem {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) : pq θ ε u ∈ bodyK θ ε :=
  subset_convexHull ℝ _ (Or.inl (Or.inr ⟨u, hu, rfl⟩))

theorem strictMonoOn_Ay : StrictMonoOn (Ay θ ε) (Icc 0 (kap θ ε)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) h.continuous_Ay.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(h.hasDerivAt_Ay x).deriv]
  exact mul_pos (h.rhoAK_pos ⟨hx.1.le, hx.2.le⟩) (h.sin_theta_add_pos ⟨hx.1.le, hx.2.le⟩)

theorem strictMonoOn_Cy : StrictMonoOn (Cy θ ε) (Icc 0 (kap θ ε)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) h.continuous_Cy.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(h.hasDerivAt_Cy x).deriv]
  exact mul_pos (h.rhoCK_pos ⟨hx.1.le, hx.2.le⟩)
    (sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, h.kap_lt, pi_pos]))

theorem strictAntiOn_qsy : StrictAntiOn (qsy θ ε) (Icc 0 (kap θ ε)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) h.continuous_qsy'.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_qsy ε h.angle x).deriv]
  exact h.Qy_neg ⟨hx.1.le, hx.2.le⟩

theorem uAK_spec {y : ℝ} (hy : y ∈ Icc (Ay θ ε 0) (Ay θ ε (kap θ ε))) :
    uAK θ ε y ∈ Icc 0 (kap θ ε) ∧ Ay θ ε (uAK θ ε y) = y :=
  Function.invFunOn_pos (intermediate_value_Icc h.kap_pos.le h.continuous_Ay.continuousOn hy)

theorem uCK_spec {y : ℝ} (hy : y ∈ Icc (-(1 / 2)) (Cy θ ε (kap θ ε))) :
    uCK θ ε y ∈ Icc 0 (kap θ ε) ∧ Cy θ ε (uCK θ ε y) = y := by
  apply Function.invFunOn_pos
  have := intermediate_value_Icc h.kap_pos.le h.continuous_Cy.continuousOn
  rw [h.Cy_zero] at this
  exact this hy

theorem uqK_spec {y : ℝ} (hy : y ∈ Icc (qsy θ ε (kap θ ε)) (1 / 2)) :
    uqK θ ε y ∈ Icc 0 (kap θ ε) ∧ qsy θ ε (uqK θ ε y) = y := by
  apply Function.invFunOn_pos
  have := intermediate_value_Icc' h.kap_pos.le h.continuous_qsy'.continuousOn
  rw [qsy_zero] at this
  exact this hy

theorem uAK_Ay {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) : uAK θ ε (Ay θ ε u) = u :=
  h.strictMonoOn_Ay.injOn.leftInvOn_invFunOn hu
theorem uCK_Cy {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) : uCK θ ε (Cy θ ε u) = u :=
  h.strictMonoOn_Cy.injOn.leftInvOn_invFunOn hu
theorem uqK_qsy {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) : uqK θ ε (qsy θ ε u) = u :=
  h.strictAntiOn_qsy.injOn.leftInvOn_invFunOn hu

theorem Ay0_le : Ay θ ε 0 ≤ Ay θ ε (kap θ ε) := h.Ay_mono le_rfl h.kap_pos.le le_rfl

theorem Ay_kap_lt : Ay θ ε (kap θ ε) < 1 / 2 := by
  rw [h.Ay_kap]; have := mul_pos h.ell_pos h.sin_eps_pos; linarith

theorem qsy_kap_gt : -(1 / 2) < qsy θ ε (kap θ ε) := by
  rw [h.qsy_kap]; have := mul_pos h.ell_pos h.sin_eps_pos; linarith

theorem Cy_kap_ge : -(1 / 2) ≤ Cy θ ε (kap θ ε) := by
  rw [← h.Cy_zero]; exact h.Cy_mono le_rfl h.kap_pos.le le_rfl

/-- `A(ϰ) ∈ Π⁺`. -/
theorem onPlus_A : sin ε * Ax θ ε (kap θ ε) + cos ε * Ay θ ε (kap θ ε) = cos ε / 2 := by
  rw [h.Ax_kap, h.Ay_kap]; ring

/-- `q(ϰ) ∈ Π⁻`. -/
theorem onMinus_q :
    sin ε * qsx θ ε (kap θ ε) + cos ε * qsy θ ε (kap θ ε) = cos ε / 2 - 1 := by
  rw [h.qsx_kap, h.qsy_kap]; linear_combination (-1 : ℝ) * h.tan_half_mul'

/-- `P⁻ ∈ Π⁻`. -/
theorem onMinus_P : sin ε * -tan (ε / 2) + cos ε * -(1 / 2) = cos ε / 2 - 1 := by
  linear_combination (-1 : ℝ) * h.tan_half_mul'

theorem xRK_Cy {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) : xRK θ ε (Cy θ ε u) = Cx θ ε u := by
  rw [xRK, if_pos (h.Cy_mono hu.1 hu.2 le_rfl), h.uCK_Cy hu]

theorem xRK_Ay {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) : xRK θ ε (Ay θ ε u) = Ax θ ε u := by
  by_cases h1 : Ay θ ε u ≤ Cy θ ε (kap θ ε)
  · rw [h.Cy_kap] at h1
    have h0 : u = 0 := h.strictMonoOn_Ay.injOn hu h.zero_mem
      (le_antisymm h1 (h.Ay_mono le_rfl hu.1 hu.2))
    subst h0
    rw [← h.Cy_kap, h.xRK_Cy h.kap_mem, h.Cx_kap]
  · rw [xRK, if_neg h1, if_pos (h.Ay_mono hu.1 hu.2 le_rfl), h.uAK_Ay hu]

theorem xRK_line {y : ℝ} (hy : y ∈ Icc (Ay θ ε (kap θ ε)) (1 / 2)) :
    xRK θ ε y = lineK (sin ε) (cos ε) (cos ε / 2) y := by
  rcases hy.1.eq_or_lt with he | hlt
  · rw [← he, h.xRK_Ay h.kap_mem]
    exact (lineK_eq h.sin_eps_pos.ne' h.onPlus_A).symm
  · have : ¬ y ≤ Cy θ ε (kap θ ε) := by
      rw [h.Cy_kap]; intro hc; linarith [h.Ay0_le]
    rw [xRK, if_neg this, if_neg (not_le.2 hlt)]

theorem xLK_qsy {u : ℝ} (hu : u ∈ Icc 0 (kap θ ε)) : xLK θ ε (qsy θ ε u) = qsx θ ε u := by
  by_cases h1 : qsy θ ε u ≤ qsy θ ε (kap θ ε)
  · have hk : u = kap θ ε := h.strictAntiOn_qsy.injOn hu h.kap_mem
      (le_antisymm h1 (h.qsy_anti hu.1 hu.2 le_rfl))
    rw [hk, xLK, if_pos le_rfl]
    exact lineK_eq h.sin_eps_pos.ne' h.onMinus_q
  · rw [xLK, if_neg h1, h.uqK_qsy hu]

theorem xLK_line {y : ℝ} (hy : y ≤ qsy θ ε (kap θ ε)) :
    xLK θ ε y = lineK (sin ε) (cos ε) (cos ε / 2 - 1) y := by
  rw [xLK, if_pos hy]

theorem fits_xy {x y : ℝ} (hz : !₂[x, y] ∈ bodyK θ ε) {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) :
    W1 θ ε t x y ≤ 1 ∧ W2 θ ε t x y ≤ 1 ∧ 0 ≤ NQ θ ε t x y ∧ -(1 / 2) ≤ y ∧ y ≤ 1 / 2 ∧
      cos ε / 2 - 1 ≤ Nz ε x y ∧ Nz ε x y ≤ cos ε / 2 := by
  have := h.mem_fitsK_of_mem hz ht
  simpa only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using this

theorem mem_stripK {x y : ℝ} (hz : !₂[x, y] ∈ bodyK θ ε) : y ∈ Icc (-(1 / 2)) (1 / 2) :=
  ⟨(h.fits_xy hz h.zero_mem).2.2.2.1, (h.fits_xy hz h.zero_mem).2.2.2.2.1⟩

/-- The left bound: the last strip `Π⁻` below `q(ϰ)`, the supporting half-plane at `q(t)`
above it. -/
theorem xLK_le {x y : ℝ} (hz : !₂[x, y] ∈ bodyK θ ε) : xLK θ ε y ≤ x := by
  have hy := h.mem_stripK hz
  by_cases h1 : y ≤ qsy θ ε (kap θ ε)
  · rw [h.xLK_line h1]
    obtain ⟨-, -, -, -, -, h6, -⟩ := h.fits_xy hz h.zero_mem
    unfold Nz at h6
    unfold lineK
    rw [div_le_iff₀ h.sin_eps_pos]
    linarith
  · have h1' := not_le.1 h1
    obtain ⟨hu, hq⟩ := h.uqK_spec ⟨h1'.le, hy.2⟩
    obtain ⟨-, -, h3, -⟩ := h.fits_xy hz hu
    unfold NQ at h3
    rw [hq, sub_self, mul_zero, zero_sub] at h3
    have := h.Qy_neg' hu
    rw [xLK, if_neg h1]
    nlinarith

/-- The right bound: the outer walls at `C(t)`, `A(t)`, and the last strip `Π⁺`. -/
theorem le_xRK {x y : ℝ} (hz : !₂[x, y] ∈ bodyK θ ε) (hy : y ∈ Ioo (-(1 / 2)) (1 / 2)) :
    x ≤ xRK θ ε y := by
  by_cases h1 : y ≤ Cy θ ε (kap θ ε)
  · obtain ⟨hu, hC⟩ := h.uCK_spec ⟨hy.1.le, h1⟩
    have hpos : 0 < uCK θ ε y := by
      refine lt_of_le_of_ne hu.1 fun he => ?_
      rw [← he, h.Cy_zero] at hC
      linarith [hy.1]
    obtain ⟨-, h2, -⟩ := h.fits_xy hz hu
    have hself := h.W2_C_self (uCK θ ε y)
    rw [hC] at hself
    have hs : 0 < sin (uCK θ ε y) :=
      sin_pos_of_pos_of_lt_pi hpos (by linarith [hu.2, h.kap_lt, pi_pos])
    unfold W2 at h2 hself
    rw [xRK, if_pos h1]
    nlinarith
  · by_cases h2 : y ≤ Ay θ ε (kap θ ε)
    · have hy0 : Ay θ ε 0 ≤ y := by rw [← h.Cy_kap]; exact (not_le.1 h1).le
      obtain ⟨hu, hA⟩ := h.uAK_spec ⟨hy0, h2⟩
      obtain ⟨h1', -⟩ := h.fits_xy hz hu
      have hself := h.W1_A_self (uAK θ ε y)
      rw [hA] at hself
      have hs := h.sin_theta_add_pos hu
      unfold W1 at h1' hself
      rw [xRK, if_neg h1, if_pos h2]
      nlinarith
    · obtain ⟨-, -, -, -, -, -, h7⟩ := h.fits_xy hz h.zero_mem
      unfold Nz at h7
      rw [xRK, if_neg h1, if_neg h2]
      unfold lineK
      rw [le_div_iff₀ h.sin_eps_pos]
      linarith

theorem left_memK {y : ℝ} (hy : y ∈ Icc (-(1 / 2)) (1 / 2)) : !₂[xLK θ ε y, y] ∈ bodyK θ ε := by
  by_cases h1 : y ≤ qsy θ ε (kap θ ε)
  · rw [h.xLK_line h1]
    refine mem_of_line h.convex_bodyK h.Pm_mem (h.pq_mem h.kap_mem) h.sin_eps_pos.ne'
      (by rw [Pm_zero', Pm_one']; exact h.onMinus_P)
      (by rw [pq_zero', pq_one']; exact h.onMinus_q)
      (by rw [Pm_one', pq_one']; exact h.qsy_kap_gt) ⟨by rw [Pm_one']; exact hy.1, ?_⟩
    rw [pq_one']; exact h1
  · obtain ⟨hu, hq⟩ := h.uqK_spec ⟨(not_le.1 h1).le, hy.2⟩
    have := h.pq_mem hu
    unfold pq at this
    rw [hq] at this
    rw [xLK, if_neg h1]
    exact this

theorem right_memK {y : ℝ} (hy : y ∈ Icc (-(1 / 2)) (1 / 2)) :
    !₂[xRK θ ε y, y] ∈ bodyK θ ε := by
  by_cases h1 : y ≤ Cy θ ε (kap θ ε)
  · obtain ⟨hu, hC⟩ := h.uCK_spec ⟨hy.1, h1⟩
    have := h.pC_mem hu
    unfold pC at this
    rw [hC] at this
    rw [xRK, if_pos h1]
    exact this
  · by_cases h2 : y ≤ Ay θ ε (kap θ ε)
    · have hy0 : Ay θ ε 0 ≤ y := by rw [← h.Cy_kap]; exact (not_le.1 h1).le
      obtain ⟨hu, hA⟩ := h.uAK_spec ⟨hy0, h2⟩
      have := h.pA_mem hu
      unfold pA at this
      rw [hA] at this
      rw [xRK, if_neg h1, if_pos h2]
      exact this
    · rw [h.xRK_line ⟨(not_le.1 h2).le, hy.2⟩]
      refine mem_of_line h.convex_bodyK (h.pA_mem h.kap_mem) h.Pp_mem h.sin_eps_pos.ne'
        (by rw [pA_zero', pA_one']; exact h.onPlus_A) (by rw [Pp_zero', Pp_one']; ring)
        (by rw [pA_one', Pp_one']; exact h.Ay_kap_lt) ⟨?_, by rw [Pp_one']; exact hy.2⟩
      rw [pA_one']; exact (not_le.1 h2).le

/-- **The slices of the body**: for `|y| < ½` the body meets the horizontal line at height `y`
in the segment `[xL(y), xR(y)]`. -/
theorem slice_eqK {y : ℝ} (hy : y ∈ Ioo (-(1 / 2)) (1 / 2)) :
    {x | !₂[x, y] ∈ bodyK θ ε} = Icc (xLK θ ε y) (xRK θ ε y) := by
  ext x
  constructor
  · intro hz
    exact ⟨h.xLK_le hz, h.le_xRK hz hy⟩
  · rintro ⟨h1, h2⟩
    exact mem_of_horizontal h.convex_bodyK (h.left_memK ⟨hy.1.le, hy.2.le⟩)
      (h.right_memK ⟨hy.1.le, hy.2.le⟩) h1 h2

theorem xLK_le_xRK {y : ℝ} (hy : y ∈ Ioo (-(1 / 2)) (1 / 2)) : xLK θ ε y ≤ xRK θ ε y :=
  h.le_xRK (h.left_memK ⟨hy.1.le, hy.2.le⟩) hy

theorem slice_emptyK {y : ℝ} (hy : y ∉ Icc (-(1 / 2)) (1 / 2)) :
    {x | !₂[x, y] ∈ bodyK θ ε} = ∅ :=
  eq_empty_of_forall_notMem fun _ hz => hy (h.mem_stripK hz)

/-! ## The substitutions -/

/-- The substitution `y = C₂(u)`. -/
theorem int_C :
    IntervalIntegrable (xRK θ ε) volume (-(1 / 2)) (Cy θ ε (kap θ ε)) ∧
      ∫ y in (-(1 / 2))..(Cy θ ε (kap θ ε)), xRK θ ε y =
        ∫ u in (0 : ℝ)..(kap θ ε), Cx θ ε u * (rhoCK θ ε u * sin u) := by
  have hd : ∀ x ∈ Icc 0 (kap θ ε), HasDerivWithinAt (Cy θ ε) (rhoCK θ ε x * sin x)
      (Icc 0 (kap θ ε)) x := fun x _ => (h.hasDerivAt_Cy x).hasDerivWithinAt
  have heq : EqOn (fun u => |rhoCK θ ε u * sin u| • xRK θ ε (Cy θ ε u))
      (fun u => Cx θ ε u * (rhoCK θ ε u * sin u)) (Icc 0 (kap θ ε)) := fun u hu => by
    simp only [smul_eq_mul]
    rw [h.xRK_Cy hu, abs_of_nonneg (mul_nonneg (h.rhoCK_pos hu).le (h.sin_nonneg' hu))]
    ring
  have hcont : Continuous fun u => Cx θ ε u * (rhoCK θ ε u * sin u) := by
    have := h.continuous_Cx; have := continuous_rhoCK (θ := θ) ε; fun_prop
  have himg : Cy θ ε '' Icc 0 (kap θ ε) = Icc (-(1 / 2)) (Cy θ ε (kap θ ε)) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨by rw [← h.Cy_zero]; exact h.Cy_mono le_rfl hu.1 hu.2, h.Cy_mono hu.1 hu.2 le_rfl⟩
    · have := intermediate_value_Icc h.kap_pos.le h.continuous_Cy.continuousOn
      rwa [h.Cy_zero] at this
  have hle := h.Cy_kap_ge
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 ?_, ?_⟩
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hd
      h.strictMonoOn_Cy.injOn]
    exact (hcont.integrableOn_Icc).congr_fun heq.symm measurableSet_Icc
  · rw [← setIntegral_Icc_eq hle, ← himg,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd h.strictMonoOn_Cy.injOn,
      ← setIntegral_Icc_eq h.kap_pos.le]
    exact setIntegral_congr_fun measurableSet_Icc heq

/-- The substitution `y = A₂(u)`. -/
theorem int_A :
    IntervalIntegrable (xRK θ ε) volume (Ay θ ε 0) (Ay θ ε (kap θ ε)) ∧
      ∫ y in (Ay θ ε 0)..(Ay θ ε (kap θ ε)), xRK θ ε y =
        ∫ u in (0 : ℝ)..(kap θ ε), Ax θ ε u * (rhoAK θ ε u * sin (θ + u)) := by
  have hd : ∀ x ∈ Icc 0 (kap θ ε), HasDerivWithinAt (Ay θ ε) (rhoAK θ ε x * sin (θ + x))
      (Icc 0 (kap θ ε)) x := fun x _ => (h.hasDerivAt_Ay x).hasDerivWithinAt
  have heq : EqOn (fun u => |rhoAK θ ε u * sin (θ + u)| • xRK θ ε (Ay θ ε u))
      (fun u => Ax θ ε u * (rhoAK θ ε u * sin (θ + u))) (Icc 0 (kap θ ε)) := fun u hu => by
    simp only [smul_eq_mul]
    rw [h.xRK_Ay hu, abs_of_nonneg (mul_pos (h.rhoAK_pos hu) (h.sin_theta_add_pos hu)).le]
    ring
  have hcont : Continuous fun u => Ax θ ε u * (rhoAK θ ε u * sin (θ + u)) := by
    have := h.continuous_Ax; have := continuous_rhoAK (θ := θ) ε; fun_prop
  have himg : Ay θ ε '' Icc 0 (kap θ ε) = Icc (Ay θ ε 0) (Ay θ ε (kap θ ε)) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨h.Ay_mono le_rfl hu.1 hu.2, h.Ay_mono hu.1 hu.2 le_rfl⟩
    · exact intermediate_value_Icc h.kap_pos.le h.continuous_Ay.continuousOn
  have hle := h.Ay0_le
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 ?_, ?_⟩
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hd
      h.strictMonoOn_Ay.injOn]
    exact (hcont.integrableOn_Icc).congr_fun heq.symm measurableSet_Icc
  · rw [← setIntegral_Icc_eq hle, ← himg,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd h.strictMonoOn_Ay.injOn,
      ← setIntegral_Icc_eq h.kap_pos.le]
    exact setIntegral_congr_fun measurableSet_Icc heq

/-- The substitution `y = q₂(u)`. -/
theorem int_q :
    IntervalIntegrable (xLK θ ε) volume (qsy θ ε (kap θ ε)) (1 / 2) ∧
      ∫ y in (qsy θ ε (kap θ ε))..(1 / 2), xLK θ ε y =
        ∫ u in (0 : ℝ)..(kap θ ε), -(qsx θ ε u * Qy θ ε u) := by
  have hd : ∀ x ∈ Icc 0 (kap θ ε), HasDerivWithinAt (qsy θ ε) (Qy θ ε x)
      (Icc 0 (kap θ ε)) x := fun x _ => (hasDerivAt_qsy ε h.angle x).hasDerivWithinAt
  have heq : EqOn (fun u => |Qy θ ε u| • xLK θ ε (qsy θ ε u))
      (fun u => -(qsx θ ε u * Qy θ ε u)) (Icc 0 (kap θ ε)) := fun u hu => by
    simp only [smul_eq_mul]
    rw [h.xLK_qsy hu, abs_of_neg (h.Qy_neg' hu)]
    ring
  have hcont : Continuous fun u => -(qsx θ ε u * Qy θ ε u) := by
    have := h.continuous_qsx'; have := continuous_rhoAK (θ := θ) ε
    have := continuous_rhoCK (θ := θ) ε; unfold Qy; fun_prop
  have himg : qsy θ ε '' Icc 0 (kap θ ε) = Icc (qsy θ ε (kap θ ε)) (1 / 2) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      have e := h.qsy_anti le_rfl hu.1 hu.2
      rw [qsy_zero] at e
      exact ⟨h.qsy_anti hu.1 hu.2 le_rfl, e⟩
    · have := intermediate_value_Icc' h.kap_pos.le h.continuous_qsy'.continuousOn
      rwa [qsy_zero] at this
  have hle : qsy θ ε (kap θ ε) ≤ 1 / 2 := by
    rw [← qsy_zero (θ := θ) (ε := ε)]; exact h.qsy_anti le_rfl h.kap_pos.le le_rfl
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 ?_, ?_⟩
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hd
      h.strictAntiOn_qsy.injOn]
    exact (hcont.integrableOn_Icc).congr_fun heq.symm measurableSet_Icc
  · rw [← setIntegral_Icc_eq hle, ← himg,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd h.strictAntiOn_qsy.injOn,
      ← setIntegral_Icc_eq h.kap_pos.le]
    exact setIntegral_congr_fun measurableSet_Icc heq

/-- The trapezoid under `[A(ϰ), P⁺]`. -/
theorem int_plus :
    IntervalIntegrable (xRK θ ε) volume (Ay θ ε (kap θ ε)) (1 / 2) ∧
      ∫ y in (Ay θ ε (kap θ ε))..(1 / 2), xRK θ ε y =
        (1 / 2 - Ay θ ε (kap θ ε)) * (Ax θ ε (kap θ ε) + 0) / 2 := by
  have hle := h.Ay_kap_lt.le
  have heq : EqOn (xRK θ ε) (lineK (sin ε) (cos ε) (cos ε / 2))
      (uIcc (Ay θ ε (kap θ ε)) (1 / 2)) := by
    rw [uIcc_of_le hle]; intro y hy; exact h.xRK_line hy
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 ?_, ?_⟩
  · refine ((continuous_lineK (sin ε) (cos ε) (cos ε / 2)).integrableOn_Icc).congr_fun ?_
      measurableSet_Icc
    rw [← uIcc_of_le hle]; exact heq.symm
  · rw [intervalIntegral.integral_congr heq, integral_lineK h.sin_eps_pos.ne',
      lineK_eq h.sin_eps_pos.ne' h.onPlus_A,
      lineK_eq (x := 0) h.sin_eps_pos.ne' (by ring)]

/-- The trapezoid under the slide `[P⁻, q(ϰ)]`. -/
theorem int_minus :
    IntervalIntegrable (xLK θ ε) volume (-(1 / 2)) (qsy θ ε (kap θ ε)) ∧
      ∫ y in (-(1 / 2))..(qsy θ ε (kap θ ε)), xLK θ ε y =
        (qsy θ ε (kap θ ε) - -(1 / 2)) * (-tan (ε / 2) + qsx θ ε (kap θ ε)) / 2 := by
  have hle := h.qsy_kap_gt.le
  have heq : EqOn (xLK θ ε) (lineK (sin ε) (cos ε) (cos ε / 2 - 1))
      (uIcc (-(1 / 2)) (qsy θ ε (kap θ ε))) := by
    rw [uIcc_of_le hle]; intro y hy; exact h.xLK_line hy.2
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 ?_, ?_⟩
  · refine ((continuous_lineK (sin ε) (cos ε) (cos ε / 2 - 1)).integrableOn_Icc).congr_fun ?_
      measurableSet_Icc
    rw [← uIcc_of_le hle]; exact heq.symm
  · rw [intervalIntegral.integral_congr heq, integral_lineK h.sin_eps_pos.ne',
      lineK_eq h.sin_eps_pos.ne' h.onMinus_P, lineK_eq h.sin_eps_pos.ne' h.onMinus_q]

/-! ## The boundary integral -/

/-- The derivative of `A₁A₂ + C₁C₂ + q₁q₂`. -/
def dPK (θ ε u : ℝ) : ℝ :=
  rhoAK θ ε u * cos (θ + u) * Ay θ ε u + Ax θ ε u * (rhoAK θ ε u * sin (θ + u)) +
    (rhoCK θ ε u * cos u * Cy θ ε u + Cx θ ε u * (rhoCK θ ε u * sin u)) +
    (Qx θ ε u * qsy θ ε u + qsx θ ε u * Qy θ ε u)

omit h in
theorem hasDerivAt_PK (h : Std θ ε) (u : ℝ) :
    HasDerivAt (fun u => Ax θ ε u * Ay θ ε u + Cx θ ε u * Cy θ ε u + qsx θ ε u * qsy θ ε u)
      (dPK θ ε u) u :=
  (((h.hasDerivAt_Ax u).mul (h.hasDerivAt_Ay u)).add
    ((h.hasDerivAt_Cx u).mul (h.hasDerivAt_Cy u))).add
    ((hasDerivAt_qsx ε h.angle u).mul (hasDerivAt_qsy ε h.angle u))

/-- **The shoelace integrand on the arcs** (proof of Proposition 18.5.1(f)): by the contact
relations, `A₁A₂′ + C₁C₂′ + q₁q₂′ = (ϱ_A + ϱ_C)/2 + (A₁A₂ + C₁C₂ + q₁q₂)′/2`. -/
theorem xdy_eqK (u : ℝ) :
    Cx θ ε u * (rhoCK θ ε u * sin u) + Ax θ ε u * (rhoAK θ ε u * sin (θ + u)) -
        -(qsx θ ε u * Qy θ ε u) =
      (rhoAK θ ε u + rhoCK θ ε u) / 2 + dPK θ ε u / 2 := by
  have k1 := h.W1_A_self u
  have k2 := h.W2_C_self u
  unfold W1 at k1
  unfold W2 at k2
  unfold dPK Qx Qy
  linear_combination (rhoAK θ ε u / 2) * k1 + (rhoCK θ ε u / 2) * k2

/-- **The slice integral equals `Q*_II(θ, ε)`.** -/
theorem integral_slicesK :
    ∫ y in (-(1 / 2))..(1 / 2), (xRK θ ε y - xLK θ ε y) = QstarII θ ε := by
  obtain ⟨hIC, eC⟩ := h.int_C
  obtain ⟨hIA, eA⟩ := h.int_A
  obtain ⟨hIP, eP⟩ := h.int_plus
  obtain ⟨hIq, eq⟩ := h.int_q
  obtain ⟨hIM, eM⟩ := h.int_minus
  have hIA' : IntervalIntegrable (xRK θ ε) volume (Cy θ ε (kap θ ε)) (Ay θ ε (kap θ ε)) := by
    rw [h.Cy_kap]; exact hIA
  have eR : ∫ y in (-(1 / 2))..(1 / 2), xRK θ ε y =
      (∫ y in (-(1 / 2))..(Cy θ ε (kap θ ε)), xRK θ ε y) +
        (∫ y in (Ay θ ε 0)..(Ay θ ε (kap θ ε)), xRK θ ε y) +
        ∫ y in (Ay θ ε (kap θ ε))..(1 / 2), xRK θ ε y := by
    rw [← h.Cy_kap, intervalIntegral.integral_add_adjacent_intervals hIC hIA',
      intervalIntegral.integral_add_adjacent_intervals (hIC.trans hIA') hIP]
  have eL : ∫ y in (-(1 / 2))..(1 / 2), xLK θ ε y =
      (∫ y in (-(1 / 2))..(qsy θ ε (kap θ ε)), xLK θ ε y) +
        ∫ y in (qsy θ ε (kap θ ε))..(1 / 2), xLK θ ε y := by
    rw [intervalIntegral.integral_add_adjacent_intervals hIM hIq]
  have cC : Continuous fun u => Cx θ ε u * (rhoCK θ ε u * sin u) := by
    have := h.continuous_Cx; have := continuous_rhoCK (θ := θ) ε; fun_prop
  have cA : Continuous fun u => Ax θ ε u * (rhoAK θ ε u * sin (θ + u)) := by
    have := h.continuous_Ax; have := continuous_rhoAK (θ := θ) ε; fun_prop
  have cq : Continuous fun u => -(qsx θ ε u * Qy θ ε u) := by
    have := h.continuous_qsx'; have := continuous_rhoAK (θ := θ) ε
    have := continuous_rhoCK (θ := θ) ε; unfold Qy; fun_prop
  have cAC : Continuous fun u => rhoAK θ ε u + rhoCK θ ε u :=
    (continuous_rhoAK (θ := θ) ε).add (continuous_rhoCK (θ := θ) ε)
  have cdP : Continuous (dPK θ ε) := by
    have := h.continuous_Ax; have := h.continuous_Ay; have := h.continuous_Cx
    have := h.continuous_Cy; have := h.continuous_qsx'; have := h.continuous_qsy'
    have := continuous_rhoAK (θ := θ) ε; have := continuous_rhoCK (θ := θ) ε
    unfold dPK Qx Qy; fun_prop
  have hsum : (∫ u in (0 : ℝ)..(kap θ ε), Cx θ ε u * (rhoCK θ ε u * sin u)) +
      (∫ u in (0 : ℝ)..(kap θ ε), Ax θ ε u * (rhoAK θ ε u * sin (θ + u))) -
      (∫ u in (0 : ℝ)..(kap θ ε), -(qsx θ ε u * Qy θ ε u)) =
      1 / 2 * (∫ u in (0 : ℝ)..(kap θ ε), (rhoAK θ ε u + rhoCK θ ε u)) +
        1 / 2 * (∫ u in (0 : ℝ)..(kap θ ε), dPK θ ε u) := by
    rw [← intervalIntegral.integral_add (cC.intervalIntegrable _ _) (cA.intervalIntegrable _ _),
      ← intervalIntegral.integral_sub
        (f := fun u => Cx θ ε u * (rhoCK θ ε u * sin u) + Ax θ ε u * (rhoAK θ ε u * sin (θ + u)))
        (g := fun u => -(qsx θ ε u * Qy θ ε u)) ((cC.add cA).intervalIntegrable _ _)
        (cq.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        (f := fun u => 1 / 2 * (rhoAK θ ε u + rhoCK θ ε u)) (g := fun u => 1 / 2 * dPK θ ε u)
        ((cAC.const_mul _).intervalIntegrable _ _) ((cdP.const_mul _).intervalIntegrable _ _)]
    congr 1
    funext u
    rw [h.xdy_eqK u]
    ring
  have hP := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := kap θ ε)
    (fun u _ => h.hasDerivAt_PK u) (cdP.intervalIntegrable _ _)
  have hQ := QstarII_eq_integral (θ := θ) ε h.angle
  have hk : kap θ ε = π - θ - ε := rfl
  rw [intervalIntegral.integral_sub ((hIC.trans hIA').trans hIP) (hIM.trans hIq), eR, eL, eC,
    eA, eP, eq, eM]
  have e := hsum
  rw [hP] at e
  rw [hQ, ← hk]
  rw [h.Cx_kap, h.Cy_kap, h.Ax_kap, h.Ay_kap, h.qsx_kap, h.qsy_kap, h.Cx_zero, h.Cy_zero,
    qsx_zero, qsy_zero] at e
  rw [h.Ax_kap, h.Ay_kap, h.qsx_kap, h.qsy_kap]
  linear_combination e + (ellII θ ε / 2) * h.tan_half_mul'

/-! ## The area -/

/-- **The area of the body** (proof of Corollary 18.7.1): `|conv Γ_{d*}| = Q*_II(θ, ε)`. -/
theorem volume_bodyK : volume (bodyK θ ε) = ENNReal.ofReal (QstarII θ ε) := by
  rw [volume_eq_lintegral_slices h.isCompact_bodyK.isClosed.measurableSet]
  have hfin : volume ({-(1 / 2), 1 / 2} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
  have hae : (fun y => volume {x : ℝ | !₂[x, y] ∈ bodyK θ ε}) =ᵐ[volume]
      (Ioo (-(1 / 2) : ℝ) (1 / 2)).indicator fun y => ENNReal.ofReal (xRK θ ε y - xLK θ ε y) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hfin] with y hy
    by_cases hy' : y ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
    · rw [h.slice_eqK hy', Real.volume_Icc, indicator_of_mem hy']
    · have : y ∉ Icc (-(1 / 2) : ℝ) (1 / 2) := by
        intro hc
        rcases eq_or_lt_of_le hc.1 with h1 | h1
        · exact hy (Or.inl h1.symm)
        rcases eq_or_lt_of_le hc.2 with h2 | h2
        · exact hy (Or.inr h2)
        exact hy' ⟨h1, h2⟩
      rw [h.slice_emptyK this, measure_empty, indicator_of_notMem hy']
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo]
  obtain ⟨hIC, -⟩ := h.int_C
  obtain ⟨hIA, -⟩ := h.int_A
  obtain ⟨hIP, -⟩ := h.int_plus
  obtain ⟨hIq, -⟩ := h.int_q
  obtain ⟨hIM, -⟩ := h.int_minus
  have hIA' : IntervalIntegrable (xRK θ ε) volume (Cy θ ε (kap θ ε)) (Ay θ ε (kap θ ε)) := by
    rw [h.Cy_kap]; exact hIA
  have hle : (-(1 / 2) : ℝ) ≤ 1 / 2 := by norm_num
  have hint : IntervalIntegrable (fun y => xRK θ ε y - xLK θ ε y) volume (-(1 / 2)) (1 / 2) :=
    ((hIC.trans hIA').trans hIP).sub (hIM.trans hIq)
  have hIoo : ∫ y in Ioo (-(1 / 2) : ℝ) (1 / 2), (xRK θ ε y - xLK θ ε y) = QstarII θ ε := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
      h.integral_slicesK]
  rw [← hIoo]
  refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).1 hint
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => sub_nonneg.2 (h.xLK_le_xRK hy)

end Std

end AngledSofa.Obtuse.Attain
