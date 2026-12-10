import SofaProof.ObtuseFive.ParamSmooth
import SofaProof.ObtuseFive.RootEqs

/-!
# The five-phase equations are `C¹` in all variables (Section 16.4.3)

For the implicit function theorem in "Counting the solutions" we need the two systems to be
continuously differentiable in `p = (θ, φ, ψ, λ)` near each root. On the open strip
`π/3 < θ < 2π/3` (where `sin θ > 0`, `cos (θ/2) > 0` and `κ₃² < 0`), every ingredient is an
elementary function or a parametric integral of one, so `contDiffOn_integral_param` applies.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology

/-- The open strip of angles `π/3 < θ < 2π/3`. -/
def AngW : Set ℝ := Ioo (π / 3) (2 * π / 3)

theorem sin_pos_W {θ : ℝ} (h : θ ∈ AngW) : 0 < sin θ :=
  sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, h.1]) (by linarith [pi_pos, h.2])

theorem cos_half_pos_W {θ : ℝ} (h : θ ∈ AngW) : 0 < cos (θ / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, h.1], by linarith [pi_pos, h.2]⟩

theorem kappa_neg_W {θ : ℝ} (h : θ ∈ AngW) : kappa3Sq θ < 0 := by
  have h1 : cos θ < 1 / 2 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos, h.2]) h.1
    rwa [cos_pi_div_three] at this
  have h2 : -(1 / 2) < cos θ := by
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos, h.1]) (by linarith [pi_pos]) h.2
    have e : cos (2 * π / 3) = -(1 / 2) := by
      rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    rwa [e] at this
  have hs := sin_pos_W h
  unfold kappa3Sq
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

theorem C₀_W {θ : ℝ} (h : θ ∈ AngW) (ξ : ℝ) : C₀ θ ξ = cos (sqrt (-kappa3Sq θ) * ξ) := by
  rw [C₀, if_neg (not_le.mpr (kappa_neg_W h))]

theorem S₁_W {θ : ℝ} (h : θ ∈ AngW) (ξ : ℝ) :
    S₁ θ ξ = sin (sqrt (-kappa3Sq θ) * ξ) / sqrt (-kappa3Sq θ) := by
  have hk : 0 < sqrt (-kappa3Sq θ) := Real.sqrt_pos.mpr (by linarith [kappa_neg_W h])
  rw [eq_div_iff hk.ne', mul_comm, sqrt_mul_S₁_of_neg (kappa_neg_W h)]

section Smooth

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {S : Set Z}

/-- Parametric `linODE` is `C¹`. -/
theorem cd_linODE (hS : IsOpen S) {k t₀ a t : Z → ℝ} {R : Z × ℝ → ℝ}
    (hk : ContDiffOn ℝ 1 k S) (hR : ContDiffOn ℝ 1 R (S ×ˢ univ)) (ht₀ : ContDiffOn ℝ 1 t₀ S)
    (ha : ContDiffOn ℝ 1 a S) (ht : ContDiffOn ℝ 1 t S) :
    ContDiffOn ℝ 1 (fun z => linODE (k z) (fun x => R (z, x)) (t₀ z) (a z) (t z)) S := by
  unfold linODE
  refine ((hk.mul (ht.sub ht₀)).exp.mul ha).add ?_
  have hF : ContDiffOn ℝ 1 (fun w : Z × ℝ => exp (k w.1 * (t w.1 - w.2)) * R w) (S ×ˢ univ) := by
    have hk' : ContDiffOn ℝ 1 (fun w : Z × ℝ => k w.1) (S ×ˢ univ) :=
      hk.comp contDiffOn_fst fun w hw => hw.1
    have ht' : ContDiffOn ℝ 1 (fun w : Z × ℝ => t w.1) (S ×ˢ univ) :=
      ht.comp contDiffOn_fst fun w hw => hw.1
    exact (hk'.mul (ht'.sub contDiffOn_snd)).exp.mul hR
  exact contDiffOn_integral_param hS hF ht₀ ht

variable {th : Z → ℝ}

theorem cd_sin (hth : ContDiffOn ℝ 1 th S) : ContDiffOn ℝ 1 (fun z => sin (th z)) S :=
  Real.contDiff_sin.comp_contDiffOn hth

theorem cd_cos (hth : ContDiffOn ℝ 1 th S) : ContDiffOn ℝ 1 (fun z => cos (th z)) S :=
  Real.contDiff_cos.comp_contDiffOn hth

theorem cd_tan_half (hth : ContDiffOn ℝ 1 th S) (hW : ∀ z ∈ S, th z ∈ AngW) :
    ContDiffOn ℝ 1 (fun z => tan (th z / 2)) S := by
  refine ((cd_sin (hth.div_const 2)).div (cd_cos (hth.div_const 2)) fun z hz =>
    (cos_half_pos_W (hW z hz)).ne').congr fun z _ => tan_eq_sin_div_cos _

theorem cd_cot (hth : ContDiffOn ℝ 1 th S) (hW : ∀ z ∈ S, th z ∈ AngW) :
    ContDiffOn ℝ 1 (fun z => cos (th z) / sin (th z)) S :=
  (cd_cos hth).div (cd_sin hth) fun z hz => (sin_pos_W (hW z hz)).ne'

theorem cd_fI (hth : ContDiffOn ℝ 1 th S) (hW : ∀ z ∈ S, th z ∈ AngW) {l t : Z → ℝ}
    (hl : ContDiffOn ℝ 1 l S) (ht : ContDiffOn ℝ 1 t S) :
    ContDiffOn ℝ 1 (fun z => fI (th z) (l z) (t z)) S := by
  unfold fI
  exact ((contDiffOn_const.add (cd_cos ht)).div (contDiffOn_const.mul (cd_sin hth))
    fun z hz => mul_ne_zero two_ne_zero (sin_pos_W (hW z hz)).ne').add (hl.mul (cd_sin ht))

theorem cd_gI (hth : ContDiffOn ℝ 1 th S) (hW : ∀ z ∈ S, th z ∈ AngW) {l t : Z → ℝ}
    (hl : ContDiffOn ℝ 1 l S) (ht : ContDiffOn ℝ 1 t S) :
    ContDiffOn ℝ 1 (fun z => gI (th z) (l z) (t z)) S := by
  unfold gI
  exact (((cd_sin ht).neg.div_const 2).sub (((cd_cos hth).mul (contDiffOn_const.add (cd_cos ht))).div
    (contDiffOn_const.mul (cd_sin hth))
    fun z hz => mul_ne_zero two_ne_zero (sin_pos_W (hW z hz)).ne')).add
    (hl.mul (cd_sin (hth.sub ht)))

theorem cd_lift {f : Z → ℝ} (hf : ContDiffOn ℝ 1 f S) :
    ContDiffOn ℝ 1 (fun w : Z × ℝ => f w.1) (S ×ˢ univ) :=
  hf.comp contDiffOn_fst fun _ hw => hw.1

theorem cd_fMid (hS : IsOpen S) (hth : ContDiffOn ℝ 1 th S) (hW : ∀ z ∈ S, th z ∈ AngW)
    {φ l t : Z → ℝ} (hφ : ContDiffOn ℝ 1 φ S) (hl : ContDiffOn ℝ 1 l S)
    (ht : ContDiffOn ℝ 1 t S) :
    ContDiffOn ℝ 1 (fun z => fMid (th z) (φ z) (l z) (t z)) S := by
  unfold fMid
  have hW' : ∀ w ∈ S ×ˢ (univ : Set ℝ), th w.1 ∈ AngW := fun w hw => hW w.1 hw.1
  exact cd_linODE hS (R := fun w => tan (th w.1 / 2) / sin (th w.1)) (cd_cot hth hW)
    ((cd_tan_half (cd_lift hth) hW').div (cd_sin (cd_lift hth))
      fun w hw => (sin_pos_W (hW' w hw)).ne') hφ (cd_fI hth hW hl hφ) ht

theorem cd_gII (hS : IsOpen S) (hth : ContDiffOn ℝ 1 th S) (hW : ∀ z ∈ S, th z ∈ AngW)
    {φ l t : Z → ℝ} (hφ : ContDiffOn ℝ 1 φ S) (hl : ContDiffOn ℝ 1 l S)
    (ht : ContDiffOn ℝ 1 t S) :
    ContDiffOn ℝ 1 (fun z => gII (th z) (φ z) (l z) (t z)) S := by
  unfold gII
  have hW' : ∀ w ∈ S ×ˢ (univ : Set ℝ), th w.1 ∈ AngW := fun w hw => hW w.1 hw.1
  have hS' : IsOpen (S ×ˢ (univ : Set ℝ)) := hS.prod isOpen_univ
  have hM := cd_fMid hS' (cd_lift hth) hW' (cd_lift hφ) (cd_lift hl) contDiffOn_snd
  have hne : ∀ w ∈ S ×ˢ (univ : Set ℝ), 2 * sin (th w.1) ≠ 0 := fun w hw =>
    mul_ne_zero two_ne_zero (sin_pos_W (hW' w hw)).ne'
  exact cd_linODE hS (R := fun w => 1 / 2 - tan (th w.1 / 2) / (2 * sin (th w.1)) -
      fMid (th w.1) (φ w.1) (l w.1) w.2 / (2 * sin (th w.1))) (cd_cot hth hW).neg
    ((contDiffOn_const.sub ((cd_tan_half (cd_lift hth) hW').div
      (contDiffOn_const.mul (cd_sin (cd_lift hth))) hne)).sub
      (hM.div (contDiffOn_const.mul (cd_sin (cd_lift hth))) hne))
    hφ (cd_gI hth hW hl hφ) ht

theorem cd_fIV (hS : IsOpen S) (hth : ContDiffOn ℝ 1 th S) (hW : ∀ z ∈ S, th z ∈ AngW)
    {φ ψ l t : Z → ℝ} (hφ : ContDiffOn ℝ 1 φ S) (hψ : ContDiffOn ℝ 1 ψ S)
    (hl : ContDiffOn ℝ 1 l S) (ht : ContDiffOn ℝ 1 t S) :
    ContDiffOn ℝ 1 (fun z => fIV (th z) (φ z) (ψ z) (l z) (t z)) S := by
  unfold fIV
  have hW' : ∀ w ∈ S ×ˢ (univ : Set ℝ), th w.1 ∈ AngW := fun w hw => hW w.1 hw.1
  have hS' : IsOpen (S ×ˢ (univ : Set ℝ)) := hS.prod isOpen_univ
  have hM := cd_fMid hS' (cd_lift hth) hW' (cd_lift hφ) (cd_lift hl)
    ((cd_lift hth).sub contDiffOn_snd)
  have hne : ∀ w ∈ S ×ˢ (univ : Set ℝ), 2 * sin (th w.1) ≠ 0 := fun w hw =>
    mul_ne_zero two_ne_zero (sin_pos_W (hW' w hw)).ne'
  exact cd_linODE hS (R := fun w => (fMid (th w.1) (φ w.1) (l w.1) (th w.1 - w.2) +
      tan (th w.1 / 2)) / (2 * sin (th w.1)) - 1 / 2) (cd_cot hth hW)
    (((hM.add (cd_tan_half (cd_lift hth) hW')).div
      (contDiffOn_const.mul (cd_sin (cd_lift hth))) hne).sub contDiffOn_const)
    (hth.sub hψ) (cd_fMid hS hth hW hφ hl (hth.sub hψ)) ht

theorem cd_kappa (hth : ContDiffOn ℝ 1 th S) (hW : ∀ z ∈ S, th z ∈ AngW) :
    ContDiffOn ℝ 1 (fun z => sqrt (-kappa3Sq (th z))) S := by
  unfold kappa3Sq
  refine ContDiffOn.sqrt ?_ fun z hz => ?_
  · refine ContDiffOn.neg (ContDiffOn.div (by
      exact contDiffOn_const.mul ((cd_cos hth).pow 2) |>.sub contDiffOn_const)
      (contDiffOn_const.mul ((cd_sin hth).pow 2)) fun z hz => ?_)
    have := sin_pos_W (hW z hz); positivity
  · have := kappa_neg_W (hW z hz)
    unfold kappa3Sq at this
    linarith

theorem cd_C₀ (hth : ContDiffOn ℝ 1 th S) (hW : ∀ z ∈ S, th z ∈ AngW) {ξ : Z → ℝ}
    (hξ : ContDiffOn ℝ 1 ξ S) : ContDiffOn ℝ 1 (fun z => C₀ (th z) (ξ z)) S :=
  (cd_cos ((cd_kappa hth hW).mul hξ)).congr fun z hz => C₀_W (hW z hz) _

theorem cd_S₁ (hth : ContDiffOn ℝ 1 th S) (hW : ∀ z ∈ S, th z ∈ AngW) {ξ : Z → ℝ}
    (hξ : ContDiffOn ℝ 1 ξ S) : ContDiffOn ℝ 1 (fun z => S₁ (th z) (ξ z)) S :=
  ((cd_sin ((cd_kappa hth hW).mul hξ)).div (cd_kappa hth hW) fun z hz =>
    (Real.sqrt_pos.mpr (by linarith [kappa_neg_W (hW z hz)])).ne').congr
    fun z hz => S₁_W (hW z hz) _

end Smooth

/-! ## The two systems as maps of `p = (θ, φ, ψ, λ)` -/

/-- The open set of parameters with `π/3 < θ < 2π/3`. -/
def SP : Set (ℝ × ℝ × ℝ × ℝ) := {p | p.1 ∈ AngW}

theorem isOpen_SP : IsOpen SP := isOpen_Ioo.preimage continuous_fst

/-- The Gerver-type system: junction and the two split moments. -/
def PhiG (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (JG p, MIG p, MRG p)

/-- The obtuse-type system: junction (J_O) and the two moments of `gII`. -/
def PhiO (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (JOf p, momentIO p.1 p.2.1 p.2.2.1 p.2.2.2, momentRO p.1 p.2.1 p.2.2.1 p.2.2.2)

section Coords

local notation "P" => ℝ × ℝ × ℝ × ℝ

theorem cdP1 {T : Set P} : ContDiffOn ℝ 1 (fun p : P => p.1) T := contDiffOn_fst
theorem cdP2 {T : Set P} : ContDiffOn ℝ 1 (fun p : P => p.2.1) T :=
  (by fun_prop : ContDiff ℝ 1 (fun p : P => p.2.1)).contDiffOn
theorem cdP3 {T : Set P} : ContDiffOn ℝ 1 (fun p : P => p.2.2.1) T :=
  (by fun_prop : ContDiff ℝ 1 (fun p : P => p.2.2.1)).contDiffOn
theorem cdP4 {T : Set P} : ContDiffOn ℝ 1 (fun p : P => p.2.2.2) T :=
  (by fun_prop : ContDiff ℝ 1 (fun p : P => p.2.2.2)).contDiffOn

theorem SP_W : ∀ p ∈ SP, p.1 ∈ AngW := fun _ hp => hp

theorem SPx_W : ∀ w ∈ SP ×ˢ (univ : Set ℝ), w.1.1 ∈ AngW := fun _ hw => hw.1

theorem isOpen_SPx : IsOpen (SP ×ˢ (univ : Set ℝ)) := isOpen_SP.prod isOpen_univ

theorem contDiffOn_JG : ContDiffOn ℝ 1 JG SP := by
  unfold JG
  exact (cd_fIV isOpen_SP cdP1 SP_W cdP2 cdP3 cdP4 (cdP1.sub cdP2)).sub
    (cd_gI cdP1 SP_W cdP4 cdP2)

theorem cd_yIV : ContDiffOn ℝ 1 (fun w : P × ℝ => yIV w.1 w.2) (SP ×ˢ univ) := by
  unfold yIV
  have h1 := cd_lift (Z := P) (S := SP) (cdP1 (T := SP))
  exact (((cd_fIV isOpen_SPx h1 SPx_W (cd_lift cdP2) (cd_lift cdP3) (cd_lift cdP4)
    (h1.sub contDiffOn_snd)).sub (cd_tan_half h1 SPx_W)).div (cd_sin h1)
    fun w hw => (sin_pos_W (SPx_W w hw)).ne').sub contDiffOn_const

theorem cd_yM : ContDiffOn ℝ 1 (fun w : P × ℝ => yM w.1 w.2) (SP ×ˢ univ) := by
  unfold yM
  have h1 := cd_lift (Z := P) (S := SP) (cdP1 (T := SP))
  exact (((cd_fMid isOpen_SPx h1 SPx_W (cd_lift cdP2) (cd_lift cdP4)
    (h1.sub contDiffOn_snd)).sub (cd_tan_half h1 SPx_W)).div (cd_sin h1)
    fun w hw => (sin_pos_W (SPx_W w hw)).ne').sub contDiffOn_const

theorem cd_yII : ContDiffOn ℝ 1
    (fun w : P × ℝ => (gII w.1.1 w.1.2.1 w.1.2.2.2 w.2 - tan (w.1.1 / 2)) / sin w.1.1 - 1)
    (SP ×ˢ univ) := by
  have h1 := cd_lift (Z := P) (S := SP) (cdP1 (T := SP))
  exact (((cd_gII isOpen_SPx h1 SPx_W (cd_lift cdP2) (cd_lift cdP4)
    contDiffOn_snd).sub (cd_tan_half h1 SPx_W)).div (cd_sin h1)
    fun w hw => (sin_pos_W (SPx_W w hw)).ne').sub contDiffOn_const

theorem cd_sinshift : ContDiffOn ℝ 1 (fun w : P × ℝ => sin (w.2 - w.1.2.1)) (SP ×ˢ univ) :=
  cd_sin (contDiffOn_snd.sub (cd_lift cdP2))

theorem cd_cosshift : ContDiffOn ℝ 1 (fun w : P × ℝ => cos (w.2 - w.1.2.1)) (SP ×ˢ univ) :=
  cd_cos (contDiffOn_snd.sub (cd_lift cdP2))

theorem contDiffOn_MIG : ContDiffOn ℝ 1 MIG SP := by
  unfold MIG
  exact (contDiffOn_integral_param isOpen_SP (cd_yIV.mul cd_sinshift) cdP2 cdP3).add
    (contDiffOn_integral_param isOpen_SP (cd_yM.mul cd_sinshift) cdP3 (cdP1.sub cdP3))

theorem contDiffOn_MRG : ContDiffOn ℝ 1 MRG SP := by
  unfold MRG
  exact ((contDiffOn_integral_param isOpen_SP (cd_yIV.mul cd_cosshift) cdP2 cdP3).add
    (contDiffOn_integral_param isOpen_SP (cd_yM.mul cd_cosshift) cdP3 (cdP1.sub cdP3))).sub
    ((cd_fI cdP1 SP_W cdP4 cdP2).sub (cd_tan_half cdP1 SP_W))

theorem contDiffOn_MIO :
    ContDiffOn ℝ 1 (fun p : P => momentIO p.1 p.2.1 p.2.2.1 p.2.2.2) SP := by
  unfold momentIO
  exact contDiffOn_integral_param isOpen_SP (cd_yII.mul cd_sinshift) cdP2 (cdP1.sub cdP3)

theorem contDiffOn_MRO :
    ContDiffOn ℝ 1 (fun p : P => momentRO p.1 p.2.1 p.2.2.1 p.2.2.2) SP := by
  unfold momentRO
  exact (contDiffOn_integral_param isOpen_SP (cd_yII.mul cd_cosshift) cdP2 (cdP1.sub cdP3)).sub
    ((cd_fI cdP1 SP_W cdP4 cdP2).sub (cd_tan_half cdP1 SP_W))

theorem contDiffOn_JOf : ContDiffOn ℝ 1 JOf SP := by
  unfold JOf
  have hM := cd_fMid isOpen_SP cdP1 SP_W cdP2 cdP4 (cdP1.sub cdP3)
  have hG := cd_gII isOpen_SP cdP1 SP_W cdP2 cdP4 (cdP1.sub cdP3)
  have hξ : ContDiffOn ℝ 1 (fun p : P => p.2.2.1 - p.1 / 2) SP := cdP3.sub (cdP1.div_const 2)
  exact (((hM.sub hG).mul (cd_sin cdP1)).mul (cd_C₀ cdP1 SP_W hξ)).add
    ((cd_S₁ cdP1 SP_W hξ).mul ((((cd_cos cdP1).add contDiffOn_const).mul (hM.add hG)).add
      (cd_tan_half cdP1 SP_W) |>.sub (cd_sin cdP1)))

theorem contDiffOn_PhiG : ContDiffOn ℝ 1 PhiG SP :=
  contDiffOn_JG.prodMk (contDiffOn_MIG.prodMk contDiffOn_MRG)

theorem contDiffOn_PhiO : ContDiffOn ℝ 1 PhiO SP :=
  contDiffOn_JOf.prodMk (contDiffOn_MIO.prodMk contDiffOn_MRO)

end Coords

end AngledSofa.ObtuseFive
