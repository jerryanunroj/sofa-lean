import SofaProof.Paper.Ch16_L1621Cut
import SofaProof.ObtuseFive.ParamSmooth

/-!
# Lemma 16.2.1 at general lengths, part 1: smooth dependence of the moment solution

Section 16.2 states: "The moments and their solution are analytic in the parameters for `L > 0`
by splitting the integrals at `d` and applying Lemma 16.1.1." We prove the `C¹` form of this,
which is all Lemma 16.2.1 and Lemma 16.3.1 use, for the explicit moment solution
`uSol`, `vSol`, `VSol` of `Ch16L1622Sol.lean` with `a = −cos θ`, `s = sin θ`.

The parameters are `q = (θ, d)` (the angle and the cut) at a fixed length `0 < L ≤ π`. On
`W0 = (0, π) × ℝ` the kernels and the moments are `C¹`; on the open set `UL L ⊆ W0` where the
denominator `s D∗ = Mden` of Lemma 16.1.1 does not vanish, the solution and the three arms
`X`, `Y₁`, `Y₂` are `C¹` jointly in `(q, x)`.

## Main results

* `cd_Sk`, `cd_Kk`, `cd_Wk`, `cd_Pk`, `cd_ee`, `cd_X0`, `cd_g1`: the kernels.
* `cd_Rsp`: the response functional of a `C¹` family of kernels.
* `cd_uSol`, `cd_vSol`, `cd_VSol` on `UL L`.
* `cd_Xs`, `cd_Y1`, `cd_Y2`: the arms, jointly in `(q, x)` on `UL L ×ˢ univ`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AngledSofa.Paper.L1621G

open Real Set Filter Topology intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.L1621
  AngledSofa.Paper.L1622 AngledSofa.ObtuseFive

section Generic

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {S : Set Z}

theorem cd_fst' {f : Z → ℝ} (hf : ContDiffOn ℝ 1 f S) :
    ContDiffOn ℝ 1 (fun w : Z × ℝ => f w.1) (S ×ˢ univ) :=
  hf.comp contDiffOn_fst fun w hw => hw.1

/-- `z ↦ S(κ z, t z) = ∫₀^{t z} e^{κ x} sin x` is `C¹`. -/
theorem cd_Sk (hS : IsOpen S) {κ t : Z → ℝ} (hκ : ContDiffOn ℝ 1 κ S)
    (ht : ContDiffOn ℝ 1 t S) : ContDiffOn ℝ 1 (fun z => Sk (κ z) (t z)) S := by
  have hF : ContDiffOn ℝ 1 (fun w : Z × ℝ => exp (κ w.1 * w.2) * sin w.2) (S ×ˢ univ) :=
    ((cd_fst' hκ).mul contDiffOn_snd).exp.mul (Real.contDiff_sin.comp_contDiffOn contDiffOn_snd)
  exact contDiffOn_integral_param (F := fun w : Z × ℝ => exp (κ w.1 * w.2) * sin w.2) hS hF
    contDiffOn_const ht

theorem cd_Kk (hS : IsOpen S) {κ t : Z → ℝ} {L : ℝ} (hL : 0 < L) (hLπ : L ≤ π)
    (hκ : ContDiffOn ℝ 1 κ S) (ht : ContDiffOn ℝ 1 t S) :
    ContDiffOn ℝ 1 (fun z => Kk (κ z) L (t z)) S := by
  unfold Kk
  refine (Real.contDiff_sin.comp_contDiffOn ht).sub ?_
  refine ((contDiffOn_const.mul (hκ.mul (contDiffOn_const.sub ht)).exp).mul
    (cd_Sk hS hκ ht)).div (cd_Sk hS hκ contDiffOn_const) fun z _ => (Sk_pos _ hL hLπ).ne'

theorem cd_Wk (hS : IsOpen S) {κ t : Z → ℝ} {L : ℝ} (hL : 0 < L) (hLπ : L ≤ π)
    (hκ : ContDiffOn ℝ 1 κ S) (ht : ContDiffOn ℝ 1 t S) :
    ContDiffOn ℝ 1 (fun z => Wk (κ z) L (t z)) S := by
  unfold Wk
  exact (((hκ.neg.mul ht).exp).mul ((cd_Sk hS hκ contDiffOn_const).sub (cd_Sk hS hκ ht))).div
    (cd_Sk hS hκ contDiffOn_const) fun z _ => (Sk_pos _ hL hLπ).ne'

theorem cd_Pk (hS : IsOpen S) {κ t : Z → ℝ} {L : ℝ} (hL : 0 < L) (hLπ : L ≤ π)
    (hκ : ContDiffOn ℝ 1 κ S) (ht : ContDiffOn ℝ 1 t S) :
    ContDiffOn ℝ 1 (fun z => Pk (κ z) L (t z)) S := by
  unfold Pk
  exact (((hκ.mul (contDiffOn_const.sub ht)).exp).mul (cd_Sk hS hκ ht)).div
    (cd_Sk hS hκ contDiffOn_const) fun z _ => (Sk_pos _ hL hLπ).ne'

theorem cd_ee {a s t : Z → ℝ} (ha : ContDiffOn ℝ 1 a S) (hs : ContDiffOn ℝ 1 s S)
    (hs0 : ∀ z ∈ S, s z ≠ 0) (ht : ContDiffOn ℝ 1 t S) :
    ContDiffOn ℝ 1 (fun z => ee (a z) (s z) (t z)) S := by
  unfold ee
  exact ((ha.div hs hs0).neg.mul ht).exp

theorem cd_X0 (hS : IsOpen S) {a s t : Z → ℝ} (ha : ContDiffOn ℝ 1 a S)
    (hs : ContDiffOn ℝ 1 s S) (hs0 : ∀ z ∈ S, s z ≠ 0) (ht : ContDiffOn ℝ 1 t S) :
    ContDiffOn ℝ 1 (fun z => X0 (a z) (s z) (t z)) S := by
  unfold X0
  have hk := ha.div hs hs0
  have hF : ContDiffOn ℝ 1 (fun w : Z × ℝ => exp (a w.1 / s w.1 * w.2)) (S ×ˢ univ) :=
    ((cd_fst' hk).mul contDiffOn_snd).exp
  exact (((hk.neg.mul ht).exp).mul (contDiffOn_integral_param
    (F := fun w : Z × ℝ => exp (a w.1 / s w.1 * w.2)) hS hF contDiffOn_const ht)).div hs hs0

theorem cd_g1 (hS : IsOpen S) {a s t : Z → ℝ} (ha : ContDiffOn ℝ 1 a S)
    (hs : ContDiffOn ℝ 1 s S) (hs0 : ∀ z ∈ S, s z ≠ 0) (ht : ContDiffOn ℝ 1 t S) :
    ContDiffOn ℝ 1 (fun z => g₁ (a z) (s z) (t z)) S := by
  unfold g₁
  exact (ha.div hs hs0).sub ((contDiffOn_const.add (cd_X0 hS ha hs hs0 ht)).div
    (contDiffOn_const.mul hs) fun z hz => mul_ne_zero two_ne_zero (hs0 z hz))

/-- **The response functional of a `C¹` family of kernels** `G z`, at a `C¹` cut `dd z` and a
`C¹` initial value `u z`, is `C¹`. -/
theorem cd_Rsp (hS : IsOpen S) {a s dd u : Z → ℝ} {L : ℝ} {G : Z → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 a S) (hs : ContDiffOn ℝ 1 s S) (hs0 : ∀ z ∈ S, s z ≠ 0)
    (hG : ContDiffOn ℝ 1 (fun w : Z × ℝ => G w.1 w.2) (S ×ˢ univ))
    (hdd : ContDiffOn ℝ 1 dd S) (hu : ContDiffOn ℝ 1 u S) :
    ContDiffOn ℝ 1 (fun z => Rsp (a z) (s z) L (G z) (dd z) (u z)) S := by
  unfold Rsp
  have hS' : IsOpen (S ×ˢ (univ : Set ℝ)) := hS.prod isOpen_univ
  have hs0' : ∀ w ∈ S ×ˢ (univ : Set ℝ), s w.1 ≠ 0 := fun w hw => hs0 w.1 hw.1
  have h1 : ContDiffOn ℝ 1 (fun w : Z × ℝ => G w.1 w.2 * g₁ (a w.1) (s w.1) w.2) (S ×ˢ univ) :=
    hG.mul (cd_g1 hS' (cd_fst' ha) (cd_fst' hs) hs0' contDiffOn_snd)
  have h2 : ContDiffOn ℝ 1 (fun w : Z × ℝ => G w.1 w.2 * ee (a w.1) (s w.1) w.2) (S ×ˢ univ) :=
    hG.mul (cd_ee (cd_fst' ha) (cd_fst' hs) hs0' contDiffOn_snd)
  have h3 : ContDiffOn ℝ 1 (fun w : Z × ℝ => G w.1 w.2 * (a w.1 / s w.1 - 1 / s w.1))
      (S ×ˢ univ) :=
    hG.mul (((cd_fst' ha).div (cd_fst' hs) hs0').sub (contDiffOn_const.div (cd_fst' hs) hs0'))
  refine ((contDiffOn_integral_param hS h1 contDiffOn_const hdd).sub
    ((hu.div (contDiffOn_const.mul hs) fun z hz => mul_ne_zero two_ne_zero (hs0 z hz)).mul
      (contDiffOn_integral_param hS h2 contDiffOn_const hdd))).add
    (contDiffOn_integral_param hS h3 hdd contDiffOn_const)

end Generic

/-! ## The parameters `q = (θ, d)` -/

/-- The parameter set `θ ∈ (0, π)`, any cut `d`. -/
def W0 : Set (ℝ × ℝ) := Ioo 0 π ×ˢ univ

theorem isOpen_W0 : IsOpen W0 := isOpen_Ioo.prod isOpen_univ

theorem sin_pos_W0 {q : ℝ × ℝ} (hq : q ∈ W0) : 0 < sin q.1 :=
  sin_pos_of_pos_of_lt_pi hq.1.1 hq.1.2

section Param

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {S : Set Z} {th : Z → ℝ}

theorem cd_a (hth : ContDiffOn ℝ 1 th S) : ContDiffOn ℝ 1 (fun z => -cos (th z)) S :=
  (Real.contDiff_cos.comp_contDiffOn hth).neg

theorem cd_s (hth : ContDiffOn ℝ 1 th S) : ContDiffOn ℝ 1 (fun z => sin (th z)) S :=
  Real.contDiff_sin.comp_contDiffOn hth

theorem cd_k (hth : ContDiffOn ℝ 1 th S) (hs0 : ∀ z ∈ S, sin (th z) ≠ 0) :
    ContDiffOn ℝ 1 (fun z => -cos (th z) / sin (th z)) S :=
  (cd_a hth).div (cd_s hth) hs0

end Param

theorem fst_W0 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => q.1) W0 := contDiffOn_fst

theorem sin_ne_W0 : ∀ q ∈ W0, sin q.1 ≠ 0 := fun q hq => (sin_pos_W0 hq).ne'

/-- `W0 × ℝ` in the variables `w = (q, x)`. -/
def W1 : Set ((ℝ × ℝ) × ℝ) := W0 ×ˢ univ

theorem isOpen_W1 : IsOpen W1 := isOpen_W0.prod isOpen_univ

theorem fst_W1 : ContDiffOn ℝ 1 (fun w : (ℝ × ℝ) × ℝ => w.1.1) W1 :=
  (contDiff_fst.comp contDiff_fst).contDiffOn

theorem sin_ne_W1 : ∀ w ∈ W1, sin w.1.1 ≠ 0 := fun w hw => sin_ne_W0 w.1 hw.1

variable {L : ℝ}

/-- The kernels of the moment problem in the variables `w = (q, x)`. -/
theorem cdK (hL : 0 < L) (hLπ : L ≤ π) :
    ContDiffOn ℝ 1 (fun w : (ℝ × ℝ) × ℝ => Kk (-cos w.1.1 / sin w.1.1) L w.2) W1 :=
  cd_Kk isOpen_W1 hL hLπ (cd_k fst_W1 sin_ne_W1) contDiffOn_snd

theorem cdW (hL : 0 < L) (hLπ : L ≤ π) :
    ContDiffOn ℝ 1 (fun w : (ℝ × ℝ) × ℝ => Wk (-cos w.1.1 / sin w.1.1) L w.2) W1 :=
  cd_Wk isOpen_W1 hL hLπ (cd_k fst_W1 sin_ne_W1) contDiffOn_snd

theorem cdP (hL : 0 < L) (hLπ : L ≤ π) :
    ContDiffOn ℝ 1 (fun w : (ℝ × ℝ) × ℝ => Pk (-cos w.1.1 / sin w.1.1) L w.2) W1 :=
  cd_Pk isOpen_W1 hL hLπ (cd_k fst_W1 sin_ne_W1) contDiffOn_snd

theorem cd_Mden (hL : 0 < L) (hLπ : L ≤ π) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => Mden (-cos q.1) (sin q.1) L q.2) W0 := by
  unfold Mden
  have h : ContDiffOn ℝ 1 (fun w : (ℝ × ℝ) × ℝ =>
      Kk (-cos w.1.1 / sin w.1.1) L w.2 * ee (-cos w.1.1) (sin w.1.1) w.2) W1 :=
    (cdK hL hLπ).mul (cd_ee (cd_a fst_W1) (cd_s fst_W1) sin_ne_W1 contDiffOn_snd)
  exact (cd_s fst_W0).sub ((contDiffOn_const.div (contDiffOn_const.mul (cd_s fst_W0))
    fun q hq => mul_ne_zero two_ne_zero (sin_ne_W0 q hq)).mul
    (contDiffOn_integral_param isOpen_W0 h contDiffOn_const contDiffOn_snd))

/-- The open set where Lemma 16.1.1's denominator `s D∗` does not vanish. -/
def UL (L : ℝ) : Set (ℝ × ℝ) :=
  W0 ∩ (fun q : ℝ × ℝ => Mden (-cos q.1) (sin q.1) L q.2) ⁻¹' {0}ᶜ

theorem isOpen_UL (hL : 0 < L) (hLπ : L ≤ π) : IsOpen (UL L) :=
  (cd_Mden hL hLπ).continuousOn.isOpen_inter_preimage isOpen_W0 isOpen_compl_singleton

theorem UL_sub : UL L ⊆ W0 := inter_subset_left

theorem Mden_ne_UL {q : ℝ × ℝ} (hq : q ∈ UL L) : Mden (-cos q.1) (sin q.1) L q.2 ≠ 0 := hq.2

/-- **The solution of the moment equations is `C¹` in `(θ, d)`** (Section 16.2). -/
theorem cd_uSol (hL : 0 < L) (hLπ : L ≤ π) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => uSol (-cos q.1) (sin q.1) L q.2) (UL L) := by
  unfold uSol
  have hs0 : ∀ q ∈ UL L, sin q.1 ≠ 0 := fun q hq => sin_ne_W0 q (UL_sub hq)
  have hK : ContDiffOn ℝ 1 (fun w : (ℝ × ℝ) × ℝ => Kk (-cos w.1.1 / sin w.1.1) L w.2)
      (UL L ×ˢ univ) := (cdK hL hLπ).mono (prod_mono UL_sub subset_rfl)
  exact (cd_Rsp (isOpen_UL hL hLπ) (G := fun q => Kk (-cos q.1 / sin q.1) L) (cd_a contDiffOn_fst)
    (cd_s contDiffOn_fst) hs0 hK contDiffOn_snd contDiffOn_const).neg.div
    ((cd_Mden hL hLπ).mono UL_sub) fun q hq => Mden_ne_UL hq

theorem cd_vSol (hL : 0 < L) (hLπ : L ≤ π) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => vSol (-cos q.1) (sin q.1) L q.2) (UL L) := by
  unfold vSol
  have hs0 : ∀ q ∈ UL L, sin q.1 ≠ 0 := fun q hq => sin_ne_W0 q (UL_sub hq)
  have hW : ContDiffOn ℝ 1 (fun w : (ℝ × ℝ) × ℝ => Wk (-cos w.1.1 / sin w.1.1) L w.2)
      (UL L ×ˢ univ) := (cdW hL hLπ).mono (prod_mono UL_sub subset_rfl)
  exact contDiffOn_const.sub (cd_Rsp (isOpen_UL hL hLπ) (G := fun q => Wk (-cos q.1 / sin q.1) L)
    (cd_a contDiffOn_fst) (cd_s contDiffOn_fst) hs0 hW contDiffOn_snd (cd_uSol hL hLπ))

theorem cd_VSol (hL : 0 < L) (hLπ : L ≤ π) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => VSol (-cos q.1) (sin q.1) L q.2) (UL L) := by
  unfold VSol
  have hs0 : ∀ q ∈ UL L, sin q.1 ≠ 0 := fun q hq => sin_ne_W0 q (UL_sub hq)
  have hP : ContDiffOn ℝ 1 (fun w : (ℝ × ℝ) × ℝ => Pk (-cos w.1.1 / sin w.1.1) L w.2)
      (UL L ×ˢ univ) := (cdP hL hLπ).mono (prod_mono UL_sub subset_rfl)
  exact contDiffOn_const.add (cd_Rsp (isOpen_UL hL hLπ) (G := fun q => Pk (-cos q.1 / sin q.1) L)
    (cd_a contDiffOn_fst) (cd_s contDiffOn_fst) hs0 hP contDiffOn_snd (cd_uSol hL hLπ))

/-! ## The arms, jointly in `(q, x)` -/

/-- `UL L × ℝ` in the variables `w = (q, x)`. -/
def UL1 (L : ℝ) : Set ((ℝ × ℝ) × ℝ) := UL L ×ˢ univ

theorem isOpen_UL1 (hL : 0 < L) (hLπ : L ≤ π) : IsOpen (UL1 L) :=
  (isOpen_UL hL hLπ).prod isOpen_univ

theorem fst_UL1 : ContDiffOn ℝ 1 (fun w : (ℝ × ℝ) × ℝ => w.1.1) (UL1 L) :=
  (contDiff_fst.comp contDiff_fst).contDiffOn

theorem sin_ne_UL1 : ∀ w ∈ UL1 L, sin w.1.1 ≠ 0 := fun w hw => sin_ne_W0 _ (UL_sub hw.1)

/-- The first arm `X(x)` of the solution. -/
theorem cd_Xs (hL : 0 < L) (hLπ : L ≤ π) :
    ContDiffOn ℝ 1 (fun w : (ℝ × ℝ) × ℝ => Xs (-cos w.1.1) (sin w.1.1) L w.1.2 w.2) (UL1 L) := by
  unfold Xs Xu
  have hu : ContDiffOn ℝ 1 (fun w : (ℝ × ℝ) × ℝ => uSol (-cos w.1.1) (sin w.1.1) L w.1.2)
      (UL1 L) := (cd_uSol hL hLπ).comp contDiffOn_fst fun w hw => hw.1
  exact (hu.mul (cd_ee (cd_a fst_UL1) (cd_s fst_UL1) sin_ne_UL1 contDiffOn_snd)).add
    (cd_X0 (isOpen_UL1 hL hLπ) (cd_a fst_UL1) (cd_s fst_UL1) sin_ne_UL1 contDiffOn_snd)

/-- The integrand `e^{-kt} (1 + X(t))` of the reflected arm before the cut, in `((q, x), t)`. -/
theorem cd_Y1int (hL : 0 < L) (hLπ : L ≤ π) :
    ContDiffOn ℝ 1 (fun w : ((ℝ × ℝ) × ℝ) × ℝ =>
      exp (-(-cos w.1.1.1 / sin w.1.1.1) * w.2) *
        (1 + Xs (-cos w.1.1.1) (sin w.1.1.1) L w.1.1.2 w.2)) (UL1 L ×ˢ univ) := by
  have hth : ContDiffOn ℝ 1 (fun w : ((ℝ × ℝ) × ℝ) × ℝ => w.1.1.1) (UL1 L ×ˢ univ) :=
    (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).contDiffOn
  have hs0 : ∀ w ∈ UL1 L ×ˢ (univ : Set ℝ), sin w.1.1.1 ≠ 0 := fun w hw =>
    sin_ne_W0 _ (UL_sub hw.1.1)
  have hX : ContDiffOn ℝ 1 (fun w : ((ℝ × ℝ) × ℝ) × ℝ =>
      Xs (-cos w.1.1.1) (sin w.1.1.1) L w.1.1.2 w.2) (UL1 L ×ˢ univ) :=
    (cd_Xs hL hLπ).comp ((contDiff_fst.comp contDiff_fst).contDiffOn.prodMk
      contDiffOn_snd) fun w hw => ⟨hw.1.1, trivial⟩
  exact ((cd_k hth hs0).neg.mul contDiffOn_snd).exp.mul (contDiffOn_const.add hX)

/-- The reflected arm before the cut, `Y₁(x)`. -/
theorem cd_Y1 (hL : 0 < L) (hLπ : L ≤ π) :
    ContDiffOn ℝ 1 (fun w : (ℝ × ℝ) × ℝ => Y1 (-cos w.1.1) (sin w.1.1) L w.1.2 w.2) (UL1 L) := by
  unfold Y1
  have hv : ContDiffOn ℝ 1 (fun w : (ℝ × ℝ) × ℝ => vSol (-cos w.1.1) (sin w.1.1) L w.1.2)
      (UL1 L) := (cd_vSol hL hLπ).comp contDiffOn_fst fun w hw => hw.1
  have hI := contDiffOn_integral_param (isOpen_UL1 hL hLπ) (cd_Y1int hL hLπ)
    (a := fun _ => (0 : ℝ)) (b := fun w => w.2) contDiffOn_const contDiffOn_snd
  exact ((cd_k fst_UL1 sin_ne_UL1).mul contDiffOn_snd).exp.mul (hv.sub
    ((contDiffOn_const.div (contDiffOn_const.mul (cd_s fst_UL1))
      fun w hw => mul_ne_zero two_ne_zero (sin_ne_UL1 w hw)).mul hI))

/-- The reflected arm after the cut, `Y₂(x)`. -/
theorem cd_Y2 (hL : 0 < L) (hLπ : L ≤ π) :
    ContDiffOn ℝ 1 (fun w : (ℝ × ℝ) × ℝ => Y2 (-cos w.1.1) (sin w.1.1) L w.1.2 w.2) (UL1 L) := by
  unfold Y2
  have hv : ContDiffOn ℝ 1 (fun w : (ℝ × ℝ) × ℝ => vSol (-cos w.1.1) (sin w.1.1) L w.1.2)
      (UL1 L) := (cd_vSol hL hLπ).comp contDiffOn_fst fun w hw => hw.1
  have hI := contDiffOn_integral_param (isOpen_UL1 hL hLπ) (cd_Y1int hL hLπ)
    (a := fun _ => (0 : ℝ)) (b := fun w => w.1.2) contDiffOn_const
    (contDiff_snd.comp contDiff_fst).contDiffOn
  have hth : ContDiffOn ℝ 1 (fun w : ((ℝ × ℝ) × ℝ) × ℝ => w.1.1.1) (UL1 L ×ˢ univ) :=
    (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).contDiffOn
  have hs0 : ∀ w ∈ UL1 L ×ˢ (univ : Set ℝ), sin w.1.1.1 ≠ 0 := fun w hw =>
    sin_ne_W0 _ (UL_sub hw.1.1)
  have hE : ContDiffOn ℝ 1 (fun w : ((ℝ × ℝ) × ℝ) × ℝ =>
      exp (-(-cos w.1.1.1 / sin w.1.1.1) * w.2)) (UL1 L ×ˢ univ) :=
    ((cd_k hth hs0).neg.mul contDiffOn_snd).exp
  have hJ := contDiffOn_integral_param (isOpen_UL1 hL hLπ) hE
    (a := fun w => w.1.2) (b := fun w => w.2)
    (contDiff_snd.comp contDiff_fst).contDiffOn contDiffOn_snd
  have h2s : ∀ w ∈ UL1 L, 2 * sin w.1.1 ≠ 0 := fun w hw =>
    mul_ne_zero two_ne_zero (sin_ne_UL1 w hw)
  exact ((cd_k fst_UL1 sin_ne_UL1).mul contDiffOn_snd).exp.mul ((hv.sub
    ((contDiffOn_const.div (contDiffOn_const.mul (cd_s fst_UL1)) h2s).mul hI)).sub
    ((contDiffOn_const.div (cd_s fst_UL1) sin_ne_UL1).mul hJ))

end AngledSofa.Paper.L1621G
