import SofaProof.ThreePhase.Match
import SofaProof.ThreeSofa.Arm

/-!
# Lemma 13.4.2 (Reflection in the middle phase), as printed

Let `π/2 ≤ θ < π`, `c = cos θ`, `s = sin θ`, `d = |c| - 1/2`, and use local time starting at
`(F, G) = (U, V)`. Along the middle equations (13.8)

  `s F' = (1 + G)/2 - |c| F`,   `s G' = |c| G - (1 + F)/2`

the difference after time `0 ≤ h ≤ θ/2` is (13.9)

  `Δ_mid(h; U, V) := G(h) - F(h) = (V - U) C₀(h) - [1 - d (U + V)] S₁(h)/s`.

Suppose `Δ_mid = 0`. Then the arms on `[0, 2h]` are reflections of each other. If `h > 0` and
`0 ≤ U < V`, they are positive in the interior, with `G > F` before the midpoint. If in addition
`d < 0` and `V ≤ 1`, then `G` decreases strictly and `F` increases strictly throughout.

The arms are any functions `F G : ℝ → ℝ` solving (13.8) on the interval in question, with
one-sided derivatives at its ends (`HasDerivWithinAt` on `Icc`). `C₀`, `S₁` are the entire
functions of `κ₃²` of the specification (`AngledSofa.C₀`, `AngledSofa.S₁`).

* `deltaMid`: the right side of (13.9).
* `mid_diff_eq`: (13.9), for every `h` in the interval of the solution (the formula needs
  only `s ≠ 0`, so no bound `h ≤ θ/2` is needed).
* `mid_unique`: two solutions agreeing at one time agree on the whole interval.
* `lemma_13_4_2`: the full statement.

The paper's proof uses uniqueness for the linear system. Here uniqueness and (13.9) both come
from two conserved quantities of the system for `Y = G - F` and `Z = d (F + G) - k`
(`k = 1` for the arms, `k = 0` for the difference of two solutions):
`C₀(t - t₀) Y - S₁(t - t₀) Z/s` and `C₀(t - t₀) Z - (d (1 + d)/s) S₁(t - t₀) Y`.
-/

noncomputable section

namespace AngledSofa

namespace Ch13

open Real Set Filter Topology

/-- The right side of (13.9):
`Δ_mid(h; U, V) = (V - U) C₀(h) - [1 - d (U + V)] S₁(h)/s`, `d = |cos θ| - 1/2`. -/
def deltaMid (θ h U V : ℝ) : ℝ :=
  (V - U) * C₀ θ h - (1 - (|cos θ| - 1 / 2) * (U + V)) * S₁ θ h / sin θ

/-- The middle equations (13.8) on `[a, b]`, with the inhomogeneity `k` (`k = 1` for the arms;
`k = 0` gives the homogeneous system solved by differences of solutions). -/
def MidSolOn (θ k a b : ℝ) (F G : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc a b,
    HasDerivWithinAt F (((k + G t) / 2 - |cos θ| * F t) / sin θ) (Icc a b) t ∧
      HasDerivWithinAt G ((|cos θ| * G t - (k + F t) / 2) / sin θ) (Icc a b) t

/-- A function with zero one-sided derivative on `[a, b]` is constant there. -/
theorem eq_of_hasDerivWithinAt_Icc_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) t) {x y : ℝ} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) : f x = f y := by
  have hc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousWithinAt
  have key : ∀ x ∈ Icc a b, f x = f a := constant_of_has_deriv_right_zero hc fun t ht =>
    (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  rw [key x hx, key y hy]

theorem kappa3Sq_mul_sin_sq {θ : ℝ} (hs : sin θ ≠ 0) :
    kappa3Sq θ * sin θ ^ 2 = (|cos θ| - 1 / 2) * (|cos θ| + 1 / 2) := by
  rw [kappa3Sq]
  have : |cos θ| ^ 2 = cos θ ^ 2 := sq_abs _
  field_simp
  nlinarith [this]

/-- **The difference formula with any base time.** For a solution of the middle equations with
inhomogeneity `k` on `[a, b]`, `Y = G - F` and `Z = d (F + G) - k` satisfy
`Y(t) = C₀(t - t₀) Y(t₀) + S₁(t - t₀) Z(t₀)/s`. -/
theorem mid_Y_eq {θ k a b : ℝ} {F G : ℝ → ℝ} (hs : sin θ ≠ 0) (hsol : MidSolOn θ k a b F G)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) :
    G t - F t = C₀ θ (t - t₀) * (G t₀ - F t₀) +
      S₁ θ (t - t₀) * ((|cos θ| - 1 / 2) * (F t₀ + G t₀) - k) / sin θ := by
  have hκ : kappa3Sq θ = (|cos θ| - 1 / 2) * (1 + (|cos θ| - 1 / 2)) / sin θ ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hs), kappa3Sq_mul_sin_sq hs]; ring
  set d := |cos θ| - 1 / 2 with hd
  -- derivatives of `Y` and `Z`
  have hY : ∀ x ∈ Icc a b, HasDerivWithinAt (fun x => G x - F x)
      ((d * (F x + G x) - k) / sin θ) (Icc a b) x := fun x hx => by
    refine ((hsol x hx).2.sub (hsol x hx).1).congr_deriv ?_
    rw [hd]; field_simp; ring
  have hZ : ∀ x ∈ Icc a b, HasDerivWithinAt (fun x => d * (F x + G x) - k)
      (d * (1 + d) * (G x - F x) / sin θ) (Icc a b) x := fun x hx => by
    refine ((((hsol x hx).1.add (hsol x hx).2).const_mul d).sub_const k).congr_deriv ?_
    rw [hd]; field_simp; ring
  have hC : ∀ x, HasDerivAt (fun x => C₀ θ (x - t₀)) (kappa3Sq θ * S₁ θ (x - t₀)) x := fun x =>
    (ThreePhaseMatch.hasDerivAt_C₀ θ (x - t₀)).comp_sub_const x t₀
  have hS : ∀ x, HasDerivAt (fun x => S₁ θ (x - t₀)) (C₀ θ (x - t₀)) x := fun x =>
    (ThreePhaseMatch.hasDerivAt_S₁ θ (x - t₀)).comp_sub_const x t₀
  -- the two conserved quantities
  have hP : ∀ x ∈ Icc a b, HasDerivWithinAt (fun x => C₀ θ (x - t₀) * (G x - F x) -
      S₁ θ (x - t₀) * (d * (F x + G x) - k) / sin θ) 0 (Icc a b) x := fun x hx => by
    refine (((hC x).hasDerivWithinAt.mul (hY x hx)).sub
      (((hS x).hasDerivWithinAt.mul (hZ x hx)).div_const (sin θ))).congr_deriv ?_
    rw [hκ]; field_simp; ring
  have hR : ∀ x ∈ Icc a b, HasDerivWithinAt (fun x => C₀ θ (x - t₀) * (d * (F x + G x) - k) -
      d * (1 + d) / sin θ * S₁ θ (x - t₀) * (G x - F x)) 0 (Icc a b) x := fun x hx => by
    refine (((hC x).hasDerivWithinAt.mul (hZ x hx)).sub
      (((hS x).hasDerivWithinAt.const_mul (d * (1 + d) / sin θ)).mul (hY x hx))).congr_deriv ?_
    rw [hκ]; field_simp; ring
  have eP := eq_of_hasDerivWithinAt_Icc_zero hP ht ht₀
  have eR := eq_of_hasDerivWithinAt_Icc_zero hR ht ht₀
  simp only [sub_self, ThreePhaseMatch.C₀_zero, ThreePhaseMatch.S₁_zero, one_mul, zero_mul,
    zero_div, sub_zero, mul_zero] at eP eR
  have hCS := ThreePhaseMatch.C₀_sq_sub θ (t - t₀)
  rw [hκ] at hCS
  -- `Y = C₀ P + S₁ R / s`
  set C := C₀ θ (t - t₀)
  set S := S₁ θ (t - t₀)
  have e : G t - F t = C * (C * (G t - F t) - S * (d * (F t + G t) - k) / sin θ) +
      S * (C * (d * (F t + G t) - k) - d * (1 + d) / sin θ * S * (G t - F t)) / sin θ := by
    field_simp
    field_simp at hCS
    linear_combination (-(G t - F t)) * hCS
  rw [e, eP, eR]

/-- **(13.9)**: for a solution of (13.8) on `[0, T]` and `0 ≤ h ≤ T`,
`G(h) - F(h) = Δ_mid(h; F(0), G(0))`. -/
theorem mid_diff_eq {θ T : ℝ} {F G : ℝ → ℝ} (hs : sin θ ≠ 0) (hsol : MidSolOn θ 1 0 T F G)
    {h : ℝ} (hh : h ∈ Icc 0 T) : G h - F h = deltaMid θ h (F 0) (G 0) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hh.1.trans hh.2⟩
  rw [mid_Y_eq hs hsol h0 hh, sub_zero, deltaMid]
  ring

/-- **Uniqueness** for the middle equations: two solutions on `[a, b]` that agree at one time
`t₀` agree on `[a, b]`. -/
theorem mid_unique {θ k a b : ℝ} {F G F₂ G₂ : ℝ → ℝ} (hs : sin θ ≠ 0)
    (h₁ : MidSolOn θ k a b F G) (h₂ : MidSolOn θ k a b F₂ G₂) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hF : F t₀ = F₂ t₀) (hG : G t₀ = G₂ t₀) :
    ∀ t ∈ Icc a b, F t = F₂ t ∧ G t = G₂ t := by
  -- the difference solves the homogeneous system
  have hdiff : MidSolOn θ 0 a b (fun x => F x - F₂ x) (fun x => G x - G₂ x) := fun x hx => by
    refine ⟨?_, ?_⟩
    · refine ((h₁ x hx).1.sub (h₂ x hx).1).congr_deriv ?_
      field_simp; ring
    · refine ((h₁ x hx).2.sub (h₂ x hx).2).congr_deriv ?_
      field_simp; ring
  have hY : ∀ t ∈ Icc a b, (G t - G₂ t) - (F t - F₂ t) = 0 := fun t ht => by
    rw [mid_Y_eq hs hdiff ht₀ ht, hF, hG]; simp
  -- then the sum is constant
  have hSum : ∀ x ∈ Icc a b, HasDerivWithinAt (fun x => (F x - F₂ x) + (G x - G₂ x)) 0
      (Icc a b) x := fun x hx => by
    refine ((hdiff x hx).1.add (hdiff x hx).2).congr_deriv ?_
    have := hY x hx
    field_simp
    linear_combination (2 * (1 / 2 + |cos θ|)) * this
  intro t ht
  have e1 := eq_of_hasDerivWithinAt_Icc_zero hSum ht ht₀
  have e2 := hY t ht
  simp only [hF, hG, sub_self, add_zero] at e1
  constructor <;> linarith

/-- The reflected pair `(G(2h - t), F(2h - t))` solves the middle equations on `[0, 2h]`. -/
theorem midSol_reflect {θ h : ℝ} {F G : ℝ → ℝ} (hsol : MidSolOn θ 1 0 (2 * h) F G) :
    MidSolOn θ 1 0 (2 * h) (fun t => G (2 * h - t)) (fun t => F (2 * h - t)) := by
  intro t ht
  have hm : MapsTo (fun t => 2 * h - t) (Icc 0 (2 * h)) (Icc 0 (2 * h)) := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have ht' : 2 * h - t ∈ Icc 0 (2 * h) := hm ht
  have hr : HasDerivWithinAt (fun t => 2 * h - t) (-1) (Icc 0 (2 * h)) t := by
    simpa using ((hasDerivAt_id t).const_sub (2 * h)).hasDerivWithinAt
  refine ⟨?_, ?_⟩
  · refine ((hsol _ ht').2.comp t hr hm).congr_deriv ?_
    field_simp; ring
  · refine ((hsol _ ht').1.comp t hr hm).congr_deriv ?_
    field_simp; ring

/-- **Lemma 13.4.2 (Reflection in the middle phase)**. Let `π/2 ≤ θ < π`, `d = |cos θ| - 1/2`,
and let `F, G` solve the middle equations (13.8) on `[0, T]`, with `U = F(0)`, `V = G(0)`.

* (13.9): `G(h) - F(h) = Δ_mid(h; U, V)` for every `h ∈ [0, T]`.

Now let `0 ≤ h ≤ θ/2` with `2h = T` and suppose `Δ_mid(h; U, V) = 0`. Then:

* the arms on `[0, 2h]` are reflections of each other: `F(2h - t) = G(t)` and `G(2h - t) = F(t)`;
* if `h > 0` and `0 ≤ U < V`, then `F, G > 0` on `(0, 2h)`, and `G > F` on `[0, h)`;
* if in addition `d < 0` and `V ≤ 1`, then `G` decreases strictly and `F` increases strictly on
  `[0, 2h]`. -/
theorem lemma_13_4_2 {θ T : ℝ} (hθ1 : π / 2 ≤ θ) (hθ2 : θ < π) {F G : ℝ → ℝ}
    (hsol : MidSolOn θ 1 0 T F G) :
    (∀ h ∈ Icc 0 T, G h - F h = deltaMid θ h (F 0) (G 0)) ∧
    ∀ h, 0 ≤ h → h ≤ θ / 2 → T = 2 * h → deltaMid θ h (F 0) (G 0) = 0 →
      (∀ t ∈ Icc 0 (2 * h), F (2 * h - t) = G t ∧ G (2 * h - t) = F t) ∧
      (0 < h → 0 ≤ F 0 → F 0 < G 0 →
        (∀ t ∈ Ioo 0 (2 * h), 0 < F t ∧ 0 < G t) ∧ (∀ t ∈ Ico 0 h, F t < G t) ∧
        (|cos θ| - 1 / 2 < 0 → G 0 ≤ 1 →
          StrictAntiOn G (Icc 0 (2 * h)) ∧ StrictMonoOn F (Icc 0 (2 * h)))) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ2
  refine ⟨fun h hh => mid_diff_eq hs.ne' hsol hh, ?_⟩
  intro h h0 hθh hT hΔ
  subst hT
  set U := F 0
  set V := G 0
  have hmem : h ∈ Icc 0 (2 * h) := ⟨h0, by linarith⟩
  have h00 : (0 : ℝ) ∈ Icc 0 (2 * h) := ⟨le_rfl, by linarith⟩
  have hFGh : F h = G h := by
    have := mid_diff_eq hs.ne' hsol hmem
    rw [hΔ] at this; linarith
  -- reflection
  have hrefl : ∀ t ∈ Icc 0 (2 * h), F (2 * h - t) = G t ∧ G (2 * h - t) = F t := by
    intro t ht
    have := mid_unique hs.ne' (midSol_reflect hsol) hsol hmem
      (by simp only [show 2 * h - h = h by ring]; exact hFGh.symm)
      (by simp only [show 2 * h - h = h by ring]; exact hFGh) t ht
    exact ⟨this.2, this.1⟩
  refine ⟨hrefl, ?_⟩
  intro hpos hU hUV
  set d := |cos θ| - 1 / 2 with hd
  have hc0 : 0 ≤ |cos θ| := abs_nonneg _
  -- `Y(t) = (V - U) S₁(h - t)/S₁(h)` on `[0, 2h]`
  have hS1h : 0 < S₁ θ h := ThreeSofa.S₁_pos hθ2 hpos hθh
  have hY : ∀ t ∈ Icc 0 (2 * h), G t - F t = (V - U) * S₁ θ (h - t) / S₁ θ h := by
    intro t ht
    have e1 := mid_Y_eq hs.ne' hsol hmem ht
    have e0 := mid_Y_eq hs.ne' hsol hmem h00
    rw [hFGh, sub_self, mul_zero, zero_add] at e1 e0
    have hn : S₁ θ (t - h) = -S₁ θ (h - t) := by rw [← S₁_neg]; ring_nf
    have hn0 : S₁ θ (0 - h) = -S₁ θ h := by rw [zero_sub, S₁_neg]
    rw [hn] at e1
    rw [hn0] at e0
    rw [eq_div_iff hS1h.ne', e1]
    change G 0 - F 0 = _ at e0
    rw [show V - U = G 0 - F 0 from rfl, e0]
    field_simp
  -- `G > F` before the midpoint
  have hGF : ∀ t ∈ Ico 0 h, F t < G t := by
    intro t ht
    have := hY t ⟨ht.1, by linarith [ht.2]⟩
    have hS : 0 < S₁ θ (h - t) := ThreeSofa.S₁_pos hθ2 (by linarith [ht.2]) (by linarith [ht.1])
    have : 0 < G t - F t := by rw [this]; exact div_pos (mul_pos (by linarith) hS) hS1h
    linarith
  -- derivatives at interior points, continuity
  have hdF : ∀ t ∈ Ioo 0 (2 * h), HasDerivAt F (((1 + G t) / 2 - |cos θ| * F t) / sin θ) t :=
    fun t ht => (hsol t (Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hdG : ∀ t ∈ Ioo 0 (2 * h), HasDerivAt G ((|cos θ| * G t - (1 + F t) / 2) / sin θ) t :=
    fun t ht => (hsol t (Ioo_subset_Icc_self ht)).2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hcF : ContinuousOn F (Icc 0 (2 * h)) := fun t ht => (hsol t ht).1.continuousWithinAt
  have hcG : ContinuousOn G (Icc 0 (2 * h)) := fun t ht => (hsol t ht).2.continuousWithinAt
  have hsub : Icc 0 h ⊆ Icc 0 (2 * h) := Icc_subset_Icc_right (by linarith)
  have hsubo : ∀ t ∈ interior (Icc 0 h), t ∈ Ioo 0 (2 * h) := fun t ht => by
    rw [interior_Icc] at ht; exact ⟨ht.1, by linarith [ht.2]⟩
  -- the sum increases on the first half
  have hSum : MonotoneOn (fun t => F t + G t) (Icc 0 h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 h) ((hcF.add hcG).mono hsub)
    · intro t ht
      exact ((hdF t (hsubo t ht)).add (hdG t (hsubo t ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [((hdF t (hsubo t ht)).add (hdG t (hsubo t ht))).deriv]
      rw [interior_Icc] at ht
      have := hGF t ⟨ht.1.le, ht.2⟩
      have e : ((1 + G t) / 2 - |cos θ| * F t) / sin θ + (|cos θ| * G t - (1 + F t) / 2) / sin θ
          = (1 / 2 + |cos θ|) * (G t - F t) / sin θ := by field_simp; ring
      rw [e]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hs.le
  have hG1 : ∀ t ∈ Icc 0 h, 0 < G t := by
    intro t ht
    have h1 := hSum ⟨le_rfl, h0⟩ ht ht.1
    rcases eq_or_lt_of_le ht.2 with e | e
    · simp only at h1
      rw [e] at h1 ⊢
      have : U < G h := by linarith
      change F 0 + G 0 ≤ F h + G h at h1
      linarith
    · have := hGF t ⟨ht.1, e⟩
      simp only at h1; linarith
  -- `F > 0` after the initial time on the first half: `e^{|c| t/s} F` increases strictly
  have hF1 : ∀ t ∈ Ioc 0 h, 0 < F t := by
    set E : ℝ → ℝ := fun t => exp (|cos θ| / sin θ * t) * F t with hE
    have hdE : ∀ t ∈ Ioo 0 (2 * h), HasDerivAt E
        (exp (|cos θ| / sin θ * t) * ((1 + G t) / (2 * sin θ))) t := fun t ht => by
      have h1 : HasDerivAt (fun t => exp (|cos θ| / sin θ * t))
          (exp (|cos θ| / sin θ * t) * (|cos θ| / sin θ)) t := by
        simpa using ((hasDerivAt_id t).const_mul (|cos θ| / sin θ)).exp
      refine (h1.mul (hdF t ht)).congr_deriv ?_
      field_simp; ring
    have hmono : StrictMonoOn E (Icc 0 h) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 h)
      · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          hcF).mono hsub
      · intro t ht
        rw [(hdE t (hsubo t ht)).deriv]
        have ht' := ht
        rw [interior_Icc] at ht'
        have := hG1 t ⟨ht'.1.le, ht'.2.le⟩
        positivity
    intro t ht
    have := hmono ⟨le_rfl, h0⟩ ⟨ht.1.le, ht.2⟩ ht.1
    simp only [hE, mul_zero, exp_zero, one_mul] at this
    have hex := exp_pos (|cos θ| / sin θ * t)
    by_contra hneg
    replace hneg := not_lt.mp hneg
    have : exp (|cos θ| / sin θ * t) * F t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hex.le hneg
    linarith
  -- interior positivity
  have hint : ∀ t ∈ Ioo 0 (2 * h), 0 < F t ∧ 0 < G t := by
    intro t ht
    rcases le_or_gt t h with hth | hth
    · exact ⟨hF1 t ⟨ht.1, hth⟩, hG1 t ⟨ht.1.le, hth⟩⟩
    · obtain ⟨r1, r2⟩ := hrefl (2 * h - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [show 2 * h - (2 * h - t) = t by ring] at r1 r2
      exact ⟨r1 ▸ hG1 _ ⟨by linarith [ht.2], by linarith⟩,
        r2 ▸ hF1 _ ⟨by linarith [ht.2], by linarith⟩⟩
  refine ⟨hint, hGF, ?_⟩
  intro hd0 hV1
  -- `F ≥ 0` on `[0, 2h]`
  have hF0 : ∀ t ∈ Icc 0 (2 * h), 0 ≤ F t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with e | e
    · rw [← e]; exact hU
    rcases eq_or_lt_of_le ht.2 with e' | e'
    · have := (hrefl 0 h00).1
      rw [sub_zero] at this
      rw [e', this]; linarith
    · exact (hint t ⟨e, e'⟩).1.le
  -- `G ≤ 1` on `[0, 2h]`
  have hGle : ∀ t ∈ Icc 0 (2 * h), G t ≤ 1 := by
    intro t ht
    refine image_le_of_deriv_right_lt_deriv_boundary' (f' := fun t =>
      (|cos θ| * G t - (1 + F t) / 2) / sin θ) (B' := fun _ => 0) hcG ?_ hV1
      continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) ?_ ht
    · intro x hx
      exact (hsol x (Ico_subset_Icc_self hx)).2.mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1))
    · intro x hx e
      rw [e]
      have := hF0 x (Ico_subset_Icc_self hx)
      apply div_neg_of_neg_of_pos _ hs
      linarith
  have hanti : StrictAntiOn G (Icc 0 (2 * h)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 (2 * h)) hcG
    intro t ht
    rw [interior_Icc] at ht
    rw [(hdG t ht).deriv]
    have h1 := hGle t (Ioo_subset_Icc_self ht)
    have h2 := hF0 t (Ioo_subset_Icc_self ht)
    have h3 : |cos θ| * G t ≤ |cos θ| := mul_le_of_le_one_right hc0 h1
    apply div_neg_of_neg_of_pos _ hs
    linarith
  refine ⟨hanti, ?_⟩
  intro a ha b hb hab
  have ra := (hrefl a ha).1
  have rb := (hrefl b hb).1
  have ha' : 2 * h - a ∈ Icc 0 (2 * h) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' : 2 * h - b ∈ Icc 0 (2 * h) := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have := hanti hb' ha' (by linarith)
  have e1 := (hrefl (2 * h - a) ha').1
  have e2 := (hrefl (2 * h - b) hb').1
  rw [show 2 * h - (2 * h - a) = a by ring] at e1
  rw [show 2 * h - (2 * h - b) = b by ring] at e2
  rw [← e1, ← e2] at this
  linarith

end Ch13

end AngledSofa
