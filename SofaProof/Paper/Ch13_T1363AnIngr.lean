import SofaProof.ObtuseFive.RegEnd2
import SofaProof.Paper.ParamIntegralAnalytic

/-!
# Theorem 13.6.3: the matching systems are real analytic

The real analytic counterpart of `ObtuseFive/RootSmooth.lean` and of the smoothness part of
`ObtuseFive/RegEnd1.lean`. On the open strip `π/3 < θ < 2π/3` every ingredient of the Gerver and
obtuse systems is an elementary real analytic function (`exp`, `sin`, `cos`, `tan (θ/2)`,
`√(-κ₃²)`, quotients by `sin θ`) or a parametric integral of one over analytic limits, so
`ParamAnalytic.analyticOnNhd_integral_param` applies at every level (`linODE`, `fMid`, `gII`,
`fIV`, the moments, `sc`). Results:

* `an_PhiG`, `an_PhiO`: `PhiG` and `PhiO` are real analytic on `SP`;
* `an_Mreg`, `an_jq`: the regularized moments and the junction are real analytic on `UQ`
  (which contains the end point `bQ`).
-/

noncomputable section

namespace AngledSofa.Paper.T1363An

open Real Set Filter Topology AngledSofa.ObtuseFive AngledSofa.Paper.ParamAnalytic

attribute [local fun_prop] analyticAt_fst analyticAt_snd

/-! ## Elementary functions -/

theorem analyticAt_sqrt_of_pos {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h : AnalyticAt ℝ (fun y => exp (log y / 2)) x :=
    ((analyticAt_log hx).div_const).rexp'
  refine h.congr ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy, div_eq_mul_inv, one_div]

section Elem

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Set Z} {th : Z → ℝ}

theorem an_sin (hth : AnalyticOnNhd ℝ th S) : AnalyticOnNhd ℝ (fun z => sin (th z)) S :=
  fun z hz => analyticAt_sin.comp (hth z hz)

theorem an_cos (hth : AnalyticOnNhd ℝ th S) : AnalyticOnNhd ℝ (fun z => cos (th z)) S :=
  fun z hz => analyticAt_cos.comp (hth z hz)

theorem an_exp (hth : AnalyticOnNhd ℝ th S) : AnalyticOnNhd ℝ (fun z => exp (th z)) S :=
  fun z hz => (hth z hz).rexp'

theorem an_tan_half (hth : AnalyticOnNhd ℝ th S) (hW : ∀ z ∈ S, th z ∈ AngW) :
    AnalyticOnNhd ℝ (fun z => tan (th z / 2)) S := by
  have h := (an_sin (hth.div_const (c := 2))).div (an_cos (hth.div_const (c := 2)))
    fun z hz => (cos_half_pos_W (hW z hz)).ne'
  simpa only [← tan_eq_sin_div_cos] using h

theorem an_cot (hth : AnalyticOnNhd ℝ th S) (hW : ∀ z ∈ S, th z ∈ AngW) :
    AnalyticOnNhd ℝ (fun z => cos (th z) / sin (th z)) S :=
  (an_cos hth).div (an_sin hth) fun z hz => (sin_pos_W (hW z hz)).ne'

theorem an_fI (hth : AnalyticOnNhd ℝ th S) (hW : ∀ z ∈ S, th z ∈ AngW) {l t : Z → ℝ}
    (hl : AnalyticOnNhd ℝ l S) (ht : AnalyticOnNhd ℝ t S) :
    AnalyticOnNhd ℝ (fun z => fI (th z) (l z) (t z)) S := by
  unfold fI
  exact ((analyticOnNhd_const.add (an_cos ht)).div (analyticOnNhd_const.mul (an_sin hth))
    fun z hz => mul_ne_zero two_ne_zero (sin_pos_W (hW z hz)).ne').add (hl.mul (an_sin ht))

theorem an_gI (hth : AnalyticOnNhd ℝ th S) (hW : ∀ z ∈ S, th z ∈ AngW) {l t : Z → ℝ}
    (hl : AnalyticOnNhd ℝ l S) (ht : AnalyticOnNhd ℝ t S) :
    AnalyticOnNhd ℝ (fun z => gI (th z) (l z) (t z)) S := by
  unfold gI
  exact (((an_sin ht).neg.div_const (c := 2)).sub (((an_cos hth).mul
    (analyticOnNhd_const.add (an_cos ht))).div (analyticOnNhd_const.mul (an_sin hth))
    fun z hz => mul_ne_zero two_ne_zero (sin_pos_W (hW z hz)).ne')).add
    (hl.mul (an_sin (hth.sub ht)))

theorem an_lift {f : Z → ℝ} (hf : AnalyticOnNhd ℝ f S) :
    AnalyticOnNhd ℝ (fun w : Z × ℝ => f w.1) (S ×ˢ univ) :=
  fun w hw => (hf w.1 hw.1).comp analyticAt_fst

theorem an_snd : AnalyticOnNhd ℝ (fun w : Z × ℝ => w.2) (S ×ˢ univ) :=
  fun _ _ => analyticAt_snd

/-- Parametric `linODE` is real analytic. -/
theorem an_linODE (hS : IsOpen S) {k t₀ a t : Z → ℝ} {R : Z × ℝ → ℝ}
    (hk : AnalyticOnNhd ℝ k S) (hR : AnalyticOnNhd ℝ R (S ×ˢ univ))
    (ht₀ : AnalyticOnNhd ℝ t₀ S) (ha : AnalyticOnNhd ℝ a S) (ht : AnalyticOnNhd ℝ t S) :
    AnalyticOnNhd ℝ (fun z => linODE (k z) (fun x => R (z, x)) (t₀ z) (a z) (t z)) S := by
  unfold linODE
  refine ((an_exp (hk.mul (ht.sub ht₀))).mul ha).add ?_
  have hF : AnalyticOnNhd ℝ (fun w : Z × ℝ => exp (k w.1 * (t w.1 - w.2)) * R w) (S ×ˢ univ) :=
    (an_exp ((an_lift hk).mul ((an_lift ht).sub an_snd))).mul hR
  exact analyticOnNhd_integral_param hS hF ht₀ ht

theorem an_fMid (hS : IsOpen S) (hth : AnalyticOnNhd ℝ th S) (hW : ∀ z ∈ S, th z ∈ AngW)
    {φ l t : Z → ℝ} (hφ : AnalyticOnNhd ℝ φ S) (hl : AnalyticOnNhd ℝ l S)
    (ht : AnalyticOnNhd ℝ t S) :
    AnalyticOnNhd ℝ (fun z => fMid (th z) (φ z) (l z) (t z)) S := by
  unfold fMid
  have hW' : ∀ w ∈ S ×ˢ (univ : Set ℝ), th w.1 ∈ AngW := fun w hw => hW w.1 hw.1
  exact an_linODE hS (R := fun w => tan (th w.1 / 2) / sin (th w.1)) (an_cot hth hW)
    ((an_tan_half (an_lift hth) hW').div (an_sin (an_lift hth))
      fun w hw => (sin_pos_W (hW' w hw)).ne') hφ (an_fI hth hW hl hφ) ht

theorem an_gII (hS : IsOpen S) (hth : AnalyticOnNhd ℝ th S) (hW : ∀ z ∈ S, th z ∈ AngW)
    {φ l t : Z → ℝ} (hφ : AnalyticOnNhd ℝ φ S) (hl : AnalyticOnNhd ℝ l S)
    (ht : AnalyticOnNhd ℝ t S) :
    AnalyticOnNhd ℝ (fun z => gII (th z) (φ z) (l z) (t z)) S := by
  unfold gII
  have hW' : ∀ w ∈ S ×ˢ (univ : Set ℝ), th w.1 ∈ AngW := fun w hw => hW w.1 hw.1
  have hS' : IsOpen (S ×ˢ (univ : Set ℝ)) := hS.prod isOpen_univ
  have hM := an_fMid hS' (an_lift hth) hW' (an_lift hφ) (an_lift hl) an_snd
  have hne : ∀ w ∈ S ×ˢ (univ : Set ℝ), 2 * sin (th w.1) ≠ 0 := fun w hw =>
    mul_ne_zero two_ne_zero (sin_pos_W (hW' w hw)).ne'
  exact an_linODE hS (R := fun w => 1 / 2 - tan (th w.1 / 2) / (2 * sin (th w.1)) -
      fMid (th w.1) (φ w.1) (l w.1) w.2 / (2 * sin (th w.1))) (an_cot hth hW).neg
    ((analyticOnNhd_const.sub ((an_tan_half (an_lift hth) hW').div
      (analyticOnNhd_const.mul (an_sin (an_lift hth))) hne)).sub
      (hM.div (analyticOnNhd_const.mul (an_sin (an_lift hth))) hne))
    hφ (an_gI hth hW hl hφ) ht

theorem an_fIV (hS : IsOpen S) (hth : AnalyticOnNhd ℝ th S) (hW : ∀ z ∈ S, th z ∈ AngW)
    {φ ψ l t : Z → ℝ} (hφ : AnalyticOnNhd ℝ φ S) (hψ : AnalyticOnNhd ℝ ψ S)
    (hl : AnalyticOnNhd ℝ l S) (ht : AnalyticOnNhd ℝ t S) :
    AnalyticOnNhd ℝ (fun z => fIV (th z) (φ z) (ψ z) (l z) (t z)) S := by
  unfold fIV
  have hW' : ∀ w ∈ S ×ˢ (univ : Set ℝ), th w.1 ∈ AngW := fun w hw => hW w.1 hw.1
  have hS' : IsOpen (S ×ˢ (univ : Set ℝ)) := hS.prod isOpen_univ
  have hM := an_fMid hS' (an_lift hth) hW' (an_lift hφ) (an_lift hl)
    ((an_lift hth).sub an_snd)
  have hne : ∀ w ∈ S ×ˢ (univ : Set ℝ), 2 * sin (th w.1) ≠ 0 := fun w hw =>
    mul_ne_zero two_ne_zero (sin_pos_W (hW' w hw)).ne'
  exact an_linODE hS (R := fun w => (fMid (th w.1) (φ w.1) (l w.1) (th w.1 - w.2) +
      tan (th w.1 / 2)) / (2 * sin (th w.1)) - 1 / 2) (an_cot hth hW)
    (((hM.add (an_tan_half (an_lift hth) hW')).div
      (analyticOnNhd_const.mul (an_sin (an_lift hth))) hne).sub analyticOnNhd_const)
    (hth.sub hψ) (an_fMid hS hth hW hφ hl (hth.sub hψ)) ht

theorem an_kappa (hth : AnalyticOnNhd ℝ th S) (hW : ∀ z ∈ S, th z ∈ AngW) :
    AnalyticOnNhd ℝ (fun z => sqrt (-kappa3Sq (th z))) S := by
  intro z hz
  have hu : AnalyticAt ℝ (fun z => -kappa3Sq (th z)) z := by
    unfold kappa3Sq
    refine AnalyticAt.neg (AnalyticAt.div ?_ ?_ ?_)
    · exact ((analyticAt_const.mul ((an_cos hth z hz).pow 2)).sub analyticAt_const)
    · exact analyticAt_const.mul ((an_sin hth z hz).pow 2)
    · have := sin_pos_W (hW z hz); positivity
  exact (analyticAt_sqrt_of_pos (by linarith [kappa_neg_W (hW z hz)])).comp hu

theorem eventually_W (hth : AnalyticOnNhd ℝ th S) (hW : ∀ z ∈ S, th z ∈ AngW) {z : Z}
    (hz : z ∈ S) : ∀ᶠ z' in 𝓝 z, th z' ∈ AngW :=
  (hth z hz).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hW z hz))

theorem an_C₀ (hth : AnalyticOnNhd ℝ th S) (hW : ∀ z ∈ S, th z ∈ AngW) {ξ : Z → ℝ}
    (hξ : AnalyticOnNhd ℝ ξ S) : AnalyticOnNhd ℝ (fun z => C₀ (th z) (ξ z)) S := fun z hz =>
  ((an_cos ((an_kappa hth hW).mul hξ)) z hz).congr <| by
    filter_upwards [eventually_W hth hW hz] with z' hz'
    exact (C₀_W hz' _).symm

theorem an_S₁ (hth : AnalyticOnNhd ℝ th S) (hW : ∀ z ∈ S, th z ∈ AngW) {ξ : Z → ℝ}
    (hξ : AnalyticOnNhd ℝ ξ S) : AnalyticOnNhd ℝ (fun z => S₁ (th z) (ξ z)) S := fun z hz =>
  (((an_sin ((an_kappa hth hW).mul hξ)).div (an_kappa hth hW) fun z hz =>
    (Real.sqrt_pos.mpr (by linarith [kappa_neg_W (hW z hz)])).ne') z hz).congr <| by
    filter_upwards [eventually_W hth hW hz] with z' hz'
    exact (S₁_W hz' _).symm

end Elem

/-! ## The two systems -/

section Coords

local notation "P" => ℝ × ℝ × ℝ × ℝ

theorem anP1 {T : Set P} : AnalyticOnNhd ℝ (fun p : P => p.1) T := fun _ _ => by fun_prop
theorem anP2 {T : Set P} : AnalyticOnNhd ℝ (fun p : P => p.2.1) T := fun _ _ => by fun_prop
theorem anP3 {T : Set P} : AnalyticOnNhd ℝ (fun p : P => p.2.2.1) T := fun _ _ => by fun_prop
theorem anP4 {T : Set P} : AnalyticOnNhd ℝ (fun p : P => p.2.2.2) T := fun _ _ => by fun_prop

theorem an_JG : AnalyticOnNhd ℝ JG SP := by
  unfold JG
  exact (an_fIV isOpen_SP anP1 SP_W anP2 anP3 anP4 (anP1.sub anP2)).sub
    (an_gI anP1 SP_W anP4 anP2)

theorem an_yIV : AnalyticOnNhd ℝ (fun w : P × ℝ => yIV w.1 w.2) (SP ×ˢ univ) := by
  unfold yIV
  have h1 := an_lift (Z := P) (S := SP) (anP1 (T := SP))
  exact (((an_fIV isOpen_SPx h1 SPx_W (an_lift anP2) (an_lift anP3) (an_lift anP4)
    (h1.sub an_snd)).sub (an_tan_half h1 SPx_W)).div (an_sin h1)
    fun w hw => (sin_pos_W (SPx_W w hw)).ne').sub analyticOnNhd_const

theorem an_yM : AnalyticOnNhd ℝ (fun w : P × ℝ => yM w.1 w.2) (SP ×ˢ univ) := by
  unfold yM
  have h1 := an_lift (Z := P) (S := SP) (anP1 (T := SP))
  exact (((an_fMid isOpen_SPx h1 SPx_W (an_lift anP2) (an_lift anP4)
    (h1.sub an_snd)).sub (an_tan_half h1 SPx_W)).div (an_sin h1)
    fun w hw => (sin_pos_W (SPx_W w hw)).ne').sub analyticOnNhd_const

theorem an_yII : AnalyticOnNhd ℝ
    (fun w : P × ℝ => (gII w.1.1 w.1.2.1 w.1.2.2.2 w.2 - tan (w.1.1 / 2)) / sin w.1.1 - 1)
    (SP ×ˢ univ) := by
  have h1 := an_lift (Z := P) (S := SP) (anP1 (T := SP))
  exact (((an_gII isOpen_SPx h1 SPx_W (an_lift anP2) (an_lift anP4)
    an_snd).sub (an_tan_half h1 SPx_W)).div (an_sin h1)
    fun w hw => (sin_pos_W (SPx_W w hw)).ne').sub analyticOnNhd_const

theorem an_sinshift : AnalyticOnNhd ℝ (fun w : P × ℝ => sin (w.2 - w.1.2.1)) (SP ×ˢ univ) :=
  an_sin (an_snd.sub (an_lift anP2))

theorem an_cosshift : AnalyticOnNhd ℝ (fun w : P × ℝ => cos (w.2 - w.1.2.1)) (SP ×ˢ univ) :=
  an_cos (an_snd.sub (an_lift anP2))

theorem an_MIG : AnalyticOnNhd ℝ MIG SP := by
  unfold MIG
  exact (analyticOnNhd_integral_param isOpen_SP (an_yIV.mul an_sinshift) anP2 anP3).add
    (analyticOnNhd_integral_param isOpen_SP (an_yM.mul an_sinshift) anP3 (anP1.sub anP3))

theorem an_MRG : AnalyticOnNhd ℝ MRG SP := by
  unfold MRG
  exact ((analyticOnNhd_integral_param isOpen_SP (an_yIV.mul an_cosshift) anP2 anP3).add
    (analyticOnNhd_integral_param isOpen_SP (an_yM.mul an_cosshift) anP3
      (anP1.sub anP3))).sub ((an_fI anP1 SP_W anP4 anP2).sub (an_tan_half anP1 SP_W))

theorem an_MIO :
    AnalyticOnNhd ℝ (fun p : P => momentIO p.1 p.2.1 p.2.2.1 p.2.2.2) SP := by
  unfold momentIO
  exact analyticOnNhd_integral_param isOpen_SP (an_yII.mul an_sinshift) anP2 (anP1.sub anP3)

theorem an_MRO :
    AnalyticOnNhd ℝ (fun p : P => momentRO p.1 p.2.1 p.2.2.1 p.2.2.2) SP := by
  unfold momentRO
  exact (analyticOnNhd_integral_param isOpen_SP (an_yII.mul an_cosshift) anP2
    (anP1.sub anP3)).sub ((an_fI anP1 SP_W anP4 anP2).sub (an_tan_half anP1 SP_W))

theorem an_JOf : AnalyticOnNhd ℝ JOf SP := by
  unfold JOf
  have hM := an_fMid isOpen_SP anP1 SP_W anP2 anP4 (anP1.sub anP3)
  have hG := an_gII isOpen_SP anP1 SP_W anP2 anP4 (anP1.sub anP3)
  have hξ : AnalyticOnNhd ℝ (fun p : P => p.2.2.1 - p.1 / 2) SP :=
    anP3.sub (anP1.div_const (c := 2))
  exact (((hM.sub hG).mul (an_sin anP1)).mul (an_C₀ anP1 SP_W hξ)).add
    ((an_S₁ anP1 SP_W hξ).mul ((((an_cos anP1).add analyticOnNhd_const).mul (hM.add hG)).add
      (an_tan_half anP1 SP_W) |>.sub (an_sin anP1)))

/-- The Gerver-type system `PhiG` is real analytic on `SP`. -/
theorem an_PhiG : AnalyticOnNhd ℝ PhiG SP := fun p hp =>
  (an_JG p hp).prod ((an_MIG p hp).prod (an_MRG p hp))

/-- The obtuse-type system `PhiO` is real analytic on `SP`. -/
theorem an_PhiO : AnalyticOnNhd ℝ PhiO SP := fun p hp =>
  (an_JOf p hp).prod ((an_MIO p hp).prod (an_MRO p hp))

end Coords

/-! ## The regularized system at the end point -/

theorem an_scf : AnalyticOnNhd ℝ scf univ := by
  unfold scf
  have hF : AnalyticOnNhd ℝ (fun w : ℝ × ℝ => cos (w.1 * w.2)) (univ ×ˢ univ) :=
    an_cos (fun _ _ => analyticAt_fst.mul analyticAt_snd)
  exact analyticOnNhd_integral_param isOpen_univ hF analyticOnNhd_const analyticOnNhd_const

theorem an_Pq : AnalyticOnNhd ℝ Pq univ := fun _ _ => by unfold Pq; fun_prop

theorem an_MIreg : AnalyticOnNhd ℝ MIreg UQ := by
  set S' : Set (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) := UQ ×ˢ univ
  have hS' : IsOpen S' := isOpen_UQ.prod isOpen_univ
  have hth : AnalyticOnNhd ℝ (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.1.1.1) S' :=
    fun _ _ => by fun_prop
  have hW : ∀ w ∈ S', (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.1.1.1) w ∈ AngW :=
    fun w hw => hw.1
  have hφ : AnalyticOnNhd ℝ (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.1.2.1) S' :=
    fun _ _ => by fun_prop
  have hl : AnalyticOnNhd ℝ (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.1.2.2) S' :=
    fun _ _ => by fun_prop
  have ht : AnalyticOnNhd ℝ (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.1.2.1 + w.1.1.2 * w.2) S' :=
    fun _ _ => by fun_prop
  have hY : AnalyticOnNhd ℝ (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
      Yg w.1.1.1 w.1.2.1 w.1.2.2 (w.1.2.1 + w.1.1.2 * w.2)) S' := by
    unfold Yg
    exact (((an_gII hS' hth hW hφ hl ht).sub (an_tan_half hth hW)).div (an_sin hth)
      fun w hw => (sin_pos_W (hW w hw)).ne').sub analyticOnNhd_const
  have hsc : AnalyticOnNhd ℝ (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.2 * scf (w.1.1.2 * w.2)) S' :=
    fun w _ => analyticAt_snd.mul ((an_scf _ (mem_univ _)).comp (by fun_prop))
  exact analyticOnNhd_integral_param isOpen_UQ (hY.mul hsc) analyticOnNhd_const
    analyticOnNhd_const

theorem an_MRreg : AnalyticOnNhd ℝ MRreg UQ := fun q hq =>
  (an_MRO (Pq q) (mapsTo_Pq hq)).comp (an_Pq q (mem_univ _))

theorem an_jq : AnalyticOnNhd ℝ jq UQ := fun q hq =>
  (an_JOf (Pq q) (mapsTo_Pq hq)).comp (an_Pq q (mem_univ _))

theorem an_Mreg : AnalyticOnNhd ℝ Mreg UQ := fun q hq => (an_MIreg q hq).prod (an_MRreg q hq)

end AngledSofa.Paper.T1363An
