import SofaProof.ObtuseFive.RootSmooth

/-!
# Theorem 13.6.3(a), "fails to be `C²` at `θ₁`": the obtuse sine moment is `C²`

The proof in Section 16.4.3 composes the obtuse sine residual `I_O` with the branch ("A `C²`
branch would make the second derivative of this composition continuous"). For this we need
`I_O` to be `C²` in `p = (θ, φ, ψ, λ)`. The repository proves the two systems `C¹`
(`ObtuseFive.RootSmooth`, from `ObtuseFive.contDiffOn_integral_param`). Here we redo that
argument for every finite order `n`:

* `contDiffOn_integral_unit_nat`: differentiation under the integral sign, `Cⁿ` form, for
  integrands with values in any Banach space (by induction on `n`, the derivative of a
  parametric integral being the parametric integral of the partial derivative);
* `contDiffOn_integral_param_nat`: the same with `Cⁿ` limits;
* `contDiffOn_MIO_nat`: the obtuse sine moment `momentIO` is `Cⁿ` on the strip `SP`.
-/

noncomputable section

universe u

namespace AngledSofa.Paper.T1363C2

open Real Set Filter Topology MeasureTheory AngledSofa.ObtuseFive

section Integral

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Differentiation under the integral sign** over `[0, 1]`, in `Cⁿ` form, for integrands with
values in a Banach space `E` (in the universe of `X`, so that the induction can pass to the
space of derivatives `X →L[ℝ] E`). -/
theorem contDiffOn_integral_unit_nat (n : ℕ) :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {U : Set X},
      IsOpen U → ∀ {G : X × ℝ → E}, ContDiffOn ℝ n G (U ×ˢ univ) →
        ContDiffOn ℝ n (fun q => ∫ s in (0 : ℝ)..1, G (q, s)) U := by
  induction n with
  | zero =>
    intro E _ _ _ U hU G hG
    simp only [CharP.cast_eq_zero, contDiffOn_zero] at hG ⊢
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun z : U × ℝ => G (z.1, z.2)) :=
      hG.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        fun z => ⟨z.1.2, trivial⟩
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : U) s => G (q, s)) hc 0 1
  | succ n ih =>
    intro E _ _ _ U hU G hG
    have hO : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
    have h1 : (1 : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.le_add_left 1 n
    have hdiff : ∀ z ∈ U ×ˢ (univ : Set ℝ), HasFDerivAt G (fderiv ℝ G z) z := fun z hz =>
      (((hG.differentiableOn (by
        exact_mod_cast Nat.succ_ne_zero n)) z hz).differentiableAt (hO.mem_nhds hz)).hasFDerivAt
    have hcont : ContinuousOn (fderiv ℝ G) (U ×ˢ univ) := hG.continuousOn_fderiv_of_isOpen hO h1
    set L : ((X × ℝ) →L[ℝ] E) →L[ℝ] (X →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ X (X × ℝ) E).flip (ContinuousLinearMap.inl ℝ X ℝ) with hL
    set G' : X → ℝ → X →L[ℝ] E := fun q s => L (fderiv ℝ G (q, s)) with hG'
    have hpart : ∀ q ∈ U, ∀ s, HasFDerivAt (fun q => G (q, s)) (G' q s) q := fun q hq s =>
      (hdiff (q, s) ⟨hq, trivial⟩).comp q (hasFDerivAt_prodMk_left q s)
    have hG'n : ContDiffOn ℝ n (fun z : X × ℝ => G' z.1 z.2) (U ×ˢ univ) := by
      have hf : ContDiffOn ℝ n (fderiv ℝ G) (U ×ˢ univ) :=
        hG.fderiv_of_isOpen hO (by push_cast; exact le_rfl)
      exact L.contDiff.comp_contDiffOn hf
    have hG'c : ContinuousOn (fun z : X × ℝ => G' z.1 z.2) (U ×ˢ univ) :=
      L.continuous.comp_continuousOn hcont
    have hGc : ContinuousOn G (U ×ˢ univ) := hG.continuousOn
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn]
    refine ⟨by simp, fun q => ∫ s in (0 : ℝ)..1, G' q s, ih hU hG'n, fun q hq => ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU q hq
    have hcb : Metric.closedBall q (δ / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hK : IsCompact (Metric.closedBall q (δ / 2) ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall q (δ / 2)).prod isCompact_Icc
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (hG'c.mono (prod_mono hcb (subset_univ _)))
    have hs : Metric.closedBall q (δ / 2) ∈ 𝓝 q := Metric.closedBall_mem_nhds q (by linarith)
    have hmeas : ∀ x ∈ U, AEStronglyMeasurable (fun s => G (x, s))
        (volume.restrict (Set.uIoc (0 : ℝ) 1)) := fun x hx =>
      (hGc.comp_continuous (continuous_const.prodMk continuous_id)
        fun s => ⟨hx, trivial⟩).aestronglyMeasurable
    have hd := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x s => G (x, s)) (F' := G') (bound := fun _ => C) (a := 0) (b := 1)
      (μ := volume) hs
      (Filter.mem_of_superset hs fun x hx => hmeas x (hcb hx))
      ((hGc.comp_continuous (continuous_const.prodMk continuous_id)
        fun s => ⟨hq, trivial⟩).intervalIntegrable 0 1)
      ((hG'c.comp_continuous (continuous_const.prodMk continuous_id)
        fun s => ⟨hq, trivial⟩).aestronglyMeasurable)
      (Eventually.of_forall fun t ht x hx => by
        have := hC (x, t) ⟨hx, Ioc_subset_Icc_self (by simpa using ht)⟩
        simpa using this)
      intervalIntegrable_const
      (Eventually.of_forall fun t _ x hx => hpart x (hcb hx) t)
    exact hd.hasFDerivWithinAt

end Integral

section Param

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- The primitive `∫ x in 0..y, F (q, x)` is `Cⁿ` in `(q, y)`. -/
theorem contDiffOn_primitive_nat (n : ℕ) {U : Set X} (hU : IsOpen U) {F : X × ℝ → ℝ}
    (hF : ContDiffOn ℝ n F (U ×ˢ univ)) :
    ContDiffOn ℝ n (fun z : X × ℝ => ∫ x in (0 : ℝ)..z.2, F (z.1, x)) (U ×ˢ univ) := by
  have e : (fun z : X × ℝ => ∫ x in (0 : ℝ)..z.2, F (z.1, x)) =
      fun z => z.2 * ∫ s in (0 : ℝ)..1, F (z.1, s * z.2) := by
    funext z
    have := intervalIntegral.smul_integral_comp_mul_right (fun x => F (z.1, x)) z.2
      (a := 0) (b := 1)
    simp only [zero_mul, one_mul, smul_eq_mul] at this
    exact this.symm
  rw [e]
  have hG : ContDiffOn ℝ n (fun w : (X × ℝ) × ℝ => F (w.1.1, w.2 * w.1.2))
      ((U ×ˢ univ) ×ˢ univ) :=
    hF.comp (by fun_prop) fun w hw => ⟨hw.1.1, trivial⟩
  exact contDiffOn_snd.mul
    (contDiffOn_integral_unit_nat n (E := ℝ) (hU.prod isOpen_univ) hG)

/-- **Integrals with `Cⁿ` integrand and `Cⁿ` limits are `Cⁿ`.** -/
theorem contDiffOn_integral_param_nat (n : ℕ) {U : Set X} (hU : IsOpen U) {F : X × ℝ → ℝ}
    (hF : ContDiffOn ℝ n F (U ×ˢ univ)) {a b : X → ℝ} (ha : ContDiffOn ℝ n a U)
    (hb : ContDiffOn ℝ n b U) :
    ContDiffOn ℝ n (fun q => ∫ x in a q..b q, F (q, x)) U := by
  have hP := contDiffOn_primitive_nat n hU hF
  have hPb : ContDiffOn ℝ n (fun q => ∫ x in (0 : ℝ)..b q, F (q, x)) U :=
    hP.comp (contDiffOn_id.prodMk hb) fun q hq => ⟨hq, trivial⟩
  have hPa : ContDiffOn ℝ n (fun q => ∫ x in (0 : ℝ)..a q, F (q, x)) U :=
    hP.comp (contDiffOn_id.prodMk ha) fun q hq => ⟨hq, trivial⟩
  refine (hPb.sub hPa).congr fun q hq => ?_
  have hi : Continuous fun x => F (q, x) :=
    hF.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun x => ⟨hq, trivial⟩
  exact (intervalIntegral.integral_interval_sub_left (hi.intervalIntegrable _ _)
    (hi.intervalIntegrable _ _)).symm

end Param

/-! ## The ingredients of the obtuse moment, `Cⁿ` -/

section Smooth

set_option linter.unusedSectionVars false

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {S : Set Z} {n : ℕ}

theorem cdn_linODE (hS : IsOpen S) {k t₀ a t : Z → ℝ} {R : Z × ℝ → ℝ}
    (hk : ContDiffOn ℝ n k S) (hR : ContDiffOn ℝ n R (S ×ˢ univ)) (ht₀ : ContDiffOn ℝ n t₀ S)
    (ha : ContDiffOn ℝ n a S) (ht : ContDiffOn ℝ n t S) :
    ContDiffOn ℝ n (fun z => linODE (k z) (fun x => R (z, x)) (t₀ z) (a z) (t z)) S := by
  unfold linODE
  refine ((hk.mul (ht.sub ht₀)).exp.mul ha).add ?_
  have hF : ContDiffOn ℝ n (fun w : Z × ℝ => exp (k w.1 * (t w.1 - w.2)) * R w) (S ×ˢ univ) := by
    have hk' : ContDiffOn ℝ n (fun w : Z × ℝ => k w.1) (S ×ˢ univ) :=
      hk.comp contDiffOn_fst fun w hw => hw.1
    have ht' : ContDiffOn ℝ n (fun w : Z × ℝ => t w.1) (S ×ˢ univ) :=
      ht.comp contDiffOn_fst fun w hw => hw.1
    exact (hk'.mul (ht'.sub contDiffOn_snd)).exp.mul hR
  exact contDiffOn_integral_param_nat n hS hF ht₀ ht

variable {th : Z → ℝ}

theorem cdn_sin (hth : ContDiffOn ℝ n th S) : ContDiffOn ℝ n (fun z => sin (th z)) S :=
  Real.contDiff_sin.comp_contDiffOn hth

theorem cdn_cos (hth : ContDiffOn ℝ n th S) : ContDiffOn ℝ n (fun z => cos (th z)) S :=
  Real.contDiff_cos.comp_contDiffOn hth

theorem cdn_tan_half (hth : ContDiffOn ℝ n th S) (hW : ∀ z ∈ S, th z ∈ AngW) :
    ContDiffOn ℝ n (fun z => tan (th z / 2)) S := by
  refine ((cdn_sin (hth.div_const 2)).div (cdn_cos (hth.div_const 2)) fun z hz =>
    (cos_half_pos_W (hW z hz)).ne').congr fun z _ => tan_eq_sin_div_cos _

theorem cdn_cot (hth : ContDiffOn ℝ n th S) (hW : ∀ z ∈ S, th z ∈ AngW) :
    ContDiffOn ℝ n (fun z => cos (th z) / sin (th z)) S :=
  (cdn_cos hth).div (cdn_sin hth) fun z hz => (sin_pos_W (hW z hz)).ne'

theorem cdn_fI (hth : ContDiffOn ℝ n th S) (hW : ∀ z ∈ S, th z ∈ AngW) {l t : Z → ℝ}
    (hl : ContDiffOn ℝ n l S) (ht : ContDiffOn ℝ n t S) :
    ContDiffOn ℝ n (fun z => fI (th z) (l z) (t z)) S := by
  unfold fI
  exact ((contDiffOn_const.add (cdn_cos ht)).div (contDiffOn_const.mul (cdn_sin hth))
    fun z hz => mul_ne_zero two_ne_zero (sin_pos_W (hW z hz)).ne').add (hl.mul (cdn_sin ht))

theorem cdn_gI (hth : ContDiffOn ℝ n th S) (hW : ∀ z ∈ S, th z ∈ AngW) {l t : Z → ℝ}
    (hl : ContDiffOn ℝ n l S) (ht : ContDiffOn ℝ n t S) :
    ContDiffOn ℝ n (fun z => gI (th z) (l z) (t z)) S := by
  unfold gI
  exact (((cdn_sin ht).neg.div_const 2).sub
    (((cdn_cos hth).mul (contDiffOn_const.add (cdn_cos ht))).div
    (contDiffOn_const.mul (cdn_sin hth))
    fun z hz => mul_ne_zero two_ne_zero (sin_pos_W (hW z hz)).ne')).add
    (hl.mul (cdn_sin (hth.sub ht)))

theorem cdn_lift {f : Z → ℝ} (hf : ContDiffOn ℝ n f S) :
    ContDiffOn ℝ n (fun w : Z × ℝ => f w.1) (S ×ˢ univ) :=
  hf.comp contDiffOn_fst fun _ hw => hw.1

theorem cdn_fMid (hS : IsOpen S) (hth : ContDiffOn ℝ n th S) (hW : ∀ z ∈ S, th z ∈ AngW)
    {φ l t : Z → ℝ} (hφ : ContDiffOn ℝ n φ S) (hl : ContDiffOn ℝ n l S)
    (ht : ContDiffOn ℝ n t S) :
    ContDiffOn ℝ n (fun z => fMid (th z) (φ z) (l z) (t z)) S := by
  unfold fMid
  have hW' : ∀ w ∈ S ×ˢ (univ : Set ℝ), th w.1 ∈ AngW := fun w hw => hW w.1 hw.1
  exact cdn_linODE hS (R := fun w => tan (th w.1 / 2) / sin (th w.1)) (cdn_cot hth hW)
    ((cdn_tan_half (cdn_lift hth) hW').div (cdn_sin (cdn_lift hth))
      fun w hw => (sin_pos_W (hW' w hw)).ne') hφ (cdn_fI hth hW hl hφ) ht

theorem cdn_gII (hS : IsOpen S) (hth : ContDiffOn ℝ n th S) (hW : ∀ z ∈ S, th z ∈ AngW)
    {φ l t : Z → ℝ} (hφ : ContDiffOn ℝ n φ S) (hl : ContDiffOn ℝ n l S)
    (ht : ContDiffOn ℝ n t S) :
    ContDiffOn ℝ n (fun z => gII (th z) (φ z) (l z) (t z)) S := by
  unfold gII
  have hW' : ∀ w ∈ S ×ˢ (univ : Set ℝ), th w.1 ∈ AngW := fun w hw => hW w.1 hw.1
  have hS' : IsOpen (S ×ˢ (univ : Set ℝ)) := hS.prod isOpen_univ
  have hM := cdn_fMid hS' (cdn_lift hth) hW' (cdn_lift hφ) (cdn_lift hl) contDiffOn_snd
  have hne : ∀ w ∈ S ×ˢ (univ : Set ℝ), 2 * sin (th w.1) ≠ 0 := fun w hw =>
    mul_ne_zero two_ne_zero (sin_pos_W (hW' w hw)).ne'
  exact cdn_linODE hS (R := fun w => 1 / 2 - tan (th w.1 / 2) / (2 * sin (th w.1)) -
      fMid (th w.1) (φ w.1) (l w.1) w.2 / (2 * sin (th w.1))) (cdn_cot hth hW).neg
    ((contDiffOn_const.sub ((cdn_tan_half (cdn_lift hth) hW').div
      (contDiffOn_const.mul (cdn_sin (cdn_lift hth))) hne)).sub
      (hM.div (contDiffOn_const.mul (cdn_sin (cdn_lift hth))) hne))
    hφ (cdn_gI hth hW hl hφ) ht

end Smooth

section Coords

local notation "P" => ℝ × ℝ × ℝ × ℝ

variable {n : ℕ}

theorem cdnP1 {T : Set P} : ContDiffOn ℝ n (fun p : P => p.1) T := contDiffOn_fst
theorem cdnP2 {T : Set P} : ContDiffOn ℝ n (fun p : P => p.2.1) T :=
  (by fun_prop : ContDiff ℝ n (fun p : P => p.2.1)).contDiffOn
theorem cdnP3 {T : Set P} : ContDiffOn ℝ n (fun p : P => p.2.2.1) T :=
  (by fun_prop : ContDiff ℝ n (fun p : P => p.2.2.1)).contDiffOn
theorem cdnP4 {T : Set P} : ContDiffOn ℝ n (fun p : P => p.2.2.2) T :=
  (by fun_prop : ContDiff ℝ n (fun p : P => p.2.2.2)).contDiffOn

theorem cdn_yII : ContDiffOn ℝ n
    (fun w : P × ℝ => (gII w.1.1 w.1.2.1 w.1.2.2.2 w.2 - tan (w.1.1 / 2)) / sin w.1.1 - 1)
    (SP ×ˢ univ) := by
  have h1 := cdn_lift (Z := P) (S := SP) (cdnP1 (n := n) (T := SP))
  exact (((cdn_gII isOpen_SPx h1 SPx_W (cdn_lift cdnP2) (cdn_lift cdnP4)
    contDiffOn_snd).sub (cdn_tan_half h1 SPx_W)).div (cdn_sin h1)
    fun w hw => (sin_pos_W (SPx_W w hw)).ne').sub contDiffOn_const

theorem cdn_sinshift : ContDiffOn ℝ n (fun w : P × ℝ => sin (w.2 - w.1.2.1)) (SP ×ˢ univ) :=
  cdn_sin (contDiffOn_snd.sub (cdn_lift cdnP2))

/-- **The obtuse sine moment `I_O` is `Cⁿ`** on the strip `SP`, for every finite `n`. -/
theorem contDiffOn_MIO_nat (n : ℕ) :
    ContDiffOn ℝ n (fun p : P => momentIO p.1 p.2.1 p.2.2.1 p.2.2.2) SP := by
  unfold momentIO
  exact contDiffOn_integral_param_nat n isOpen_SP (cdn_yII.mul cdn_sinshift) cdnP2
    (cdnP1.sub cdnP3)

/-- **`I_O` is `C²`** near every point of the strip `SP`. -/
theorem contDiffAt_MIO_two {p : P} (hp : p ∈ SP) :
    ContDiffAt ℝ 2 (fun p : P => momentIO p.1 p.2.1 p.2.2.1 p.2.2.2) p :=
  (contDiffOn_MIO_nat 2).contDiffAt (isOpen_SP.mem_nhds hp)

end Coords

end AngledSofa.Paper.T1363C2
