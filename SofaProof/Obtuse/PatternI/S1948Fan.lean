import SofaProof.Obtuse.PatternI.S1948Kin

/-!
# Theorem 19.4.8: the fan formula

The proof of Theorem 19.4.8 closes the corner path along a wall at both ends, as in
`C_α[r, u]` before Lemma 19.4.4. We use the closed curve
`[X(r), q(r)] · q|[r,u] · [q(u), X(u)] · [X(u), X(r)]` (`cycJ q X r u`), where
`X(t) = q(t) + m(t) w(t)` is a point of the wall line through `q(t)` with direction
`w(t) = v(t + c)`, at a fixed height `X(t)₂ = h`. For `h = 0` this is the paper's `C_α[r, u]`.

**Fan formula** (`cycJ_fan`):
`J = ∫_r^u (m (q' × w) − m²/2) dt = ∫_r^u ∫_0^{m(t)} (q' − ν w') × w dν dt`.

The inner integrand is the Jacobian `∂_tΦ × ∂_νΦ` of the fan `Φ(t, ν) = q(t) + ν w(t)` (19.10).
This is the area formula for the parametrized region swept by the segment `[q(t), X(t)]`,
proved here by the fundamental theorem of calculus. It needs no winding numbers. The key
point is that `X` stays on a horizontal line, so the floor term `J(X(u), X(r))` has the local
derivative `−½ X × X'`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

/-- The signed area `J` of the closed curve `[X(r), q(r)] · q|[r,u] · [q(u), X(u)] · [X(u), X(r)]`. -/
def cycJ (q X : ℝ → ℝ²) (r u : ℝ) : ℝ :=
  Acute.segJ (X r) (q r) + Acute.curveJ q r u + Acute.segJ (q u) (X u) + Acute.segJ (X u) (X r)

theorem hasDerivAt_coord {f : ℝ → ℝ²} {f' : ℝ²} {t : ℝ} (h : HasDerivAt f f' t) (i : Fin 2) :
    HasDerivAt (fun s => f s i) (f' i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_cross {f g : ℝ → ℝ²} {f' g' : ℝ²} {t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => Acute.cross (f s) (g s)) (Acute.cross f' (g t) + Acute.cross (f t) g') t := by
  have h := ((hasDerivAt_coord hf 0).mul (hasDerivAt_coord hg 1)).sub
    ((hasDerivAt_coord hf 1).mul (hasDerivAt_coord hg 0))
  unfold Acute.cross
  refine h.congr_deriv ?_
  ring

theorem segJ_self (p : ℝ²) : Acute.segJ p p = 0 := by simp [Acute.segJ, Acute.cross]; ring

/-- **The fan formula.** For a curve `q` differentiable on `[r, u]` with continuous derivative,
a direction `w(t) = v(t + c)` and a differentiable `m` with `(q + m w)₂ = h` on `[r, u]`:
`J([X(r), q(r)] · q|[r,u] · [q(u), X(u)] · [X(u), X(r)]) = ∫_r^u (m (q' × w) − m²/2)`. -/
theorem cycJ_fan {q dq : ℝ → ℝ²} {m dm : ℝ → ℝ} {c h r e : ℝ} (hru : r ≤ e)
    (hq : ∀ t ∈ Icc r e, HasDerivAt q (dq t) t) (hdq : ContinuousOn dq (Icc r e))
    (hm : ∀ t ∈ Icc r e, HasDerivAt m (dm t) t)
    (hX : ∀ t ∈ Icc r e, (q t + m t • v (t + c)) 1 = h) :
    cycJ q (fun t => q t + m t • v (t + c)) r e =
      ∫ t in r..e, (m t * Acute.cross (dq t) (v (t + c)) - m t ^ 2 / 2) := by
  set X : ℝ → ℝ² := fun t => q t + m t • v (t + c) with hXdef
  have hqc : ContinuousOn q (Icc r e) := fun t ht => (hq t ht).continuousAt.continuousWithinAt
  have hmc : ContinuousOn m (Icc r e) := fun t ht => (hm t ht).continuousAt.continuousWithinAt
  have hvc : Continuous fun t => v (t + c) := continuous_v.comp (continuous_add_const c)
  have hcrc : Continuous fun p : ℝ² × ℝ² => Acute.cross p.1 p.2 := by
    unfold Acute.cross; fun_prop
  -- the curve integral
  have hcurve : Acute.curveJ q r e = (1 / 2) * ∫ t in r..e, Acute.cross (q t) (dq t) := by
    unfold Acute.curveJ
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hru] at ht
    simp only [(hq t ht).deriv]
  have hc1 : ContinuousOn (fun t => Acute.cross (q t) (dq t)) (Icc r e) :=
    hcrc.comp_continuousOn (hqc.prodMk hdq)
  have hc2 : ContinuousOn (fun t => m t * Acute.cross (dq t) (v (t + c)) - m t ^ 2 / 2)
      (Icc r e) := by
    refine (hmc.mul (hcrc.comp_continuousOn (hdq.prodMk hvc.continuousOn))).sub
      ((hmc.pow 2).div_const 2)
  -- the boundary term
  set H : ℝ → ℝ := fun t => Acute.segJ (q t) (X t) + Acute.segJ (X t) (X r) with hH
  have hXd : ∀ t ∈ Icc r e, HasDerivAt X (dq t + dm t • v (t + c) - m t • u (t + c)) t := by
    intro t ht
    have h1 := (hm t ht).smul ((hasDerivAt_v (t + c)).comp_add_const t c)
    refine ((hq t ht).add h1).congr_deriv ?_
    simp only [smul_neg]; abel
  have hHd : ∀ t ∈ Ioo r e, HasDerivAt H
      (m t * Acute.cross (dq t) (v (t + c)) - m t ^ 2 / 2 - 1 / 2 * Acute.cross (q t) (dq t)) t := by
    intro t ht
    have htI : t ∈ Icc r e := Ioo_subset_Icc_self ht
    have hX' := hXd t htI
    have h1 := (hasDerivAt_cross (hq t htI) hX').const_mul (1 / 2)
    have h2 := (hasDerivAt_cross hX' (hasDerivAt_const t (X r))).const_mul (1 / 2)
    -- the height of `X` is constant near `t`
    have hev : (fun s => X s 1) =ᶠ[𝓝 t] fun _ => h :=
      Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs => hX s hs
    have hX1 : (dq t + dm t • v (t + c) - m t • u (t + c)) 1 = 0 :=
      (hasDerivAt_coord hX' 1).unique ((hasDerivAt_const t h).congr_of_eventuallyEq hev)
    have hXt : X t 1 = h := hX t htI
    have hXr : X r 1 = h := hX r ⟨le_rfl, hru⟩
    refine (h1.add h2).congr_deriv ?_
    simp only [hXdef, Acute.cross, v, u, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hX1 hXt hXr ⊢
    linear_combination (cos (t + c) * m t / 2 + dm t * sin (t + c) / 2 - dq t 0 / 2) * hXt +
      (-(q r 0 - m r * sin (r + c)) / 2 - m t * sin (t + c) / 2 + q t 0 / 2) * hX1 +
      (-cos (t + c) * m t / 2 - dm t * sin (t + c) / 2 + dq t 0 / 2) * hXr +
      (-(m t) ^ 2 / 2) * sin_sq_add_cos_sq (t + c)
  have hHc : ContinuousOn H (Icc r e) := by
    have hXc : ContinuousOn X (Icc r e) := hqc.add (hmc.smul hvc.continuousOn)
    unfold Acute.segJ at hH
    exact ((continuousOn_const.mul (hcrc.comp_continuousOn (hqc.prodMk hXc))).add
      (continuousOn_const.mul (hcrc.comp_continuousOn (hXc.prodMk continuousOn_const))))
  have hint : IntervalIntegrable
      (fun t => m t * Acute.cross (dq t) (v (t + c)) - m t ^ 2 / 2 - 1 / 2 * Acute.cross (q t) (dq t))
      volume r e :=
    (hc2.sub (continuousOn_const.mul hc1)).intervalIntegrable_of_Icc hru
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hru hHc hHd hint
  have hI1 : IntervalIntegrable (fun t => Acute.cross (q t) (dq t)) volume r e :=
    hc1.intervalIntegrable_of_Icc hru
  have hI2 : IntervalIntegrable (fun t => m t * Acute.cross (dq t) (v (t + c)) - m t ^ 2 / 2)
      volume r e := hc2.intervalIntegrable_of_Icc hru
  rw [intervalIntegral.integral_sub hI2 (hI1.const_mul _),
    intervalIntegral.integral_const_mul] at hFTC
  have hHr : H r = Acute.segJ (q r) (X r) := by simp [hH, segJ_self]
  have hanti : Acute.segJ (X r) (q r) = -Acute.segJ (q r) (X r) := by
    simp [Acute.segJ, Acute.cross]; ring
  unfold cycJ
  rw [hcurve, hanti]
  simp only [hH] at hFTC hHr
  linarith

end AngledSofa.Obtuse.PatternI
