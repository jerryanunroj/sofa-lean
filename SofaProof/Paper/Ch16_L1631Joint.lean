import SofaProof.Paper.Ch16_L1631Acc

/-!
# Section 16.2: the moment solution is `C¹` jointly in the angle, the length and the cut

Section 16.2 states: "The moments and their solution are analytic in the parameters for `L > 0`
by splitting the integrals at `d` and applying Lemma 16.1.1." `Ch16_L1621GSmooth.lean` proves
the `C¹` form in `(θ, d)` at a fixed length. The orientation argument of Section 16.4.3
("Continuation from the right angle") also differentiates in the length `L`, so here we prove
the `C¹` form jointly in `z = (θ, L, d)`, on the open set `UL3` where `θ ∈ (0, π)`,
`L ∈ (0, π)` and the denominator `s D∗ = Mden` of Lemma 16.1.1 does not vanish.

## Main results

* `cd3_uSol`, `cd3_vSol`, `cd3_VSol`, `cd3_Xd`: the solution `u, v, V` and the first arm at the
  cut, `X(d)`, are `C¹` on `UL3`.
* `gap3`, `cut3`: the gap `𝒟 = V − X(d)` and the cut residual `d + 2Φ + L − θ` as functions of
  `(θ, L, d)`; at fixed `L` they are `L1631G.gapQ L` and `L1631G.cutRes L`.
* `diff_gap3`, `diff_cut3`: both are differentiable at every `(θ, L, d)` with
  `θ ∈ [π/2, θ₂]`, `0 < L ≤ H_max = θ₂/2`, `0 ≤ d ≤ L`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AngledSofa.Paper.L1631J

open Real Set Filter Topology intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.L1621
  AngledSofa.Paper.L1622 AngledSofa.ObtuseFive AngledSofa.Paper.L1621G AngledSofa.Paper.L1631G

section Generic

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {S : Set Z}

/-- `Kk` with a moving length. -/
theorem cd3_Kk (hS : IsOpen S) {κ L t : Z → ℝ} (hLS : ∀ z ∈ S, 0 < L z ∧ L z ≤ π)
    (hκ : ContDiffOn ℝ 1 κ S) (hL : ContDiffOn ℝ 1 L S) (ht : ContDiffOn ℝ 1 t S) :
    ContDiffOn ℝ 1 (fun z => Kk (κ z) (L z) (t z)) S := by
  unfold Kk
  refine (Real.contDiff_sin.comp_contDiffOn ht).sub ?_
  refine (((Real.contDiff_sin.comp_contDiffOn hL).mul (hκ.mul (hL.sub ht)).exp).mul
    (cd_Sk hS hκ ht)).div (cd_Sk hS hκ hL) fun z hz =>
      (Sk_pos _ (hLS z hz).1 (hLS z hz).2).ne'

theorem cd3_Wk (hS : IsOpen S) {κ L t : Z → ℝ} (hLS : ∀ z ∈ S, 0 < L z ∧ L z ≤ π)
    (hκ : ContDiffOn ℝ 1 κ S) (hL : ContDiffOn ℝ 1 L S) (ht : ContDiffOn ℝ 1 t S) :
    ContDiffOn ℝ 1 (fun z => Wk (κ z) (L z) (t z)) S := by
  unfold Wk
  exact (((hκ.neg.mul ht).exp).mul ((cd_Sk hS hκ hL).sub (cd_Sk hS hκ ht))).div
    (cd_Sk hS hκ hL) fun z hz => (Sk_pos _ (hLS z hz).1 (hLS z hz).2).ne'

theorem cd3_Pk (hS : IsOpen S) {κ L t : Z → ℝ} (hLS : ∀ z ∈ S, 0 < L z ∧ L z ≤ π)
    (hκ : ContDiffOn ℝ 1 κ S) (hL : ContDiffOn ℝ 1 L S) (ht : ContDiffOn ℝ 1 t S) :
    ContDiffOn ℝ 1 (fun z => Pk (κ z) (L z) (t z)) S := by
  unfold Pk
  exact (((hκ.mul (hL.sub ht)).exp).mul (cd_Sk hS hκ ht)).div
    (cd_Sk hS hκ hL) fun z hz => (Sk_pos _ (hLS z hz).1 (hLS z hz).2).ne'

/-- **The response functional with a moving length.** -/
theorem cd3_Rsp (hS : IsOpen S) {a s dd u L : Z → ℝ} {G : Z → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 a S) (hs : ContDiffOn ℝ 1 s S) (hs0 : ∀ z ∈ S, s z ≠ 0)
    (hG : ContDiffOn ℝ 1 (fun w : Z × ℝ => G w.1 w.2) (S ×ˢ univ))
    (hdd : ContDiffOn ℝ 1 dd S) (hu : ContDiffOn ℝ 1 u S) (hL : ContDiffOn ℝ 1 L S) :
    ContDiffOn ℝ 1 (fun z => Rsp (a z) (s z) (L z) (G z) (dd z) (u z)) S := by
  unfold Rsp
  have hs0' : ∀ w ∈ S ×ˢ (univ : Set ℝ), s w.1 ≠ 0 := fun w hw => hs0 w.1 hw.1
  have hS' : IsOpen (S ×ˢ (univ : Set ℝ)) := hS.prod isOpen_univ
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
    (contDiffOn_integral_param hS h3 hdd hL)

end Generic

/-! ## The parameters `z = (θ, L, d)` -/

/-- The parameter set: `θ ∈ (0, π)`, `L ∈ (0, π)`, any cut `d`. -/
def W3 : Set (ℝ × ℝ × ℝ) := Ioo 0 π ×ˢ Ioo 0 π ×ˢ univ

theorem isOpen_W3 : IsOpen W3 := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)

theorem sin_ne_W3 : ∀ z ∈ W3, sin z.1 ≠ 0 := fun z hz =>
  (sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2).ne'

theorem L_W3 : ∀ z ∈ W3, 0 < z.2.1 ∧ z.2.1 ≤ π := fun z hz => ⟨hz.2.1.1, hz.2.1.2.le⟩

/-- `W3 × ℝ` in the variables `w = (z, x)`. -/
def W3x : Set ((ℝ × ℝ × ℝ) × ℝ) := W3 ×ˢ univ

theorem isOpen_W3x : IsOpen W3x := isOpen_W3.prod isOpen_univ

theorem cd_th3 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × ℝ => z.1) W3 := contDiffOn_fst

theorem cd_L3 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × ℝ => z.2.1) W3 :=
  (contDiff_fst.comp contDiff_snd).contDiffOn

theorem cd_d3 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × ℝ => z.2.2) W3 :=
  (contDiff_snd.comp contDiff_snd).contDiffOn

theorem cd_th3x : ContDiffOn ℝ 1 (fun w : (ℝ × ℝ × ℝ) × ℝ => w.1.1) W3x :=
  (contDiff_fst.comp contDiff_fst).contDiffOn

theorem cd_L3x : ContDiffOn ℝ 1 (fun w : (ℝ × ℝ × ℝ) × ℝ => w.1.2.1) W3x :=
  (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).contDiffOn

theorem sin_ne_W3x : ∀ w ∈ W3x, sin w.1.1 ≠ 0 := fun w hw => sin_ne_W3 w.1 hw.1

theorem L_W3x : ∀ w ∈ W3x, 0 < w.1.2.1 ∧ w.1.2.1 ≤ π := fun w hw => L_W3 w.1 hw.1

theorem cdK3 : ContDiffOn ℝ 1
    (fun w : (ℝ × ℝ × ℝ) × ℝ => Kk (-cos w.1.1 / sin w.1.1) w.1.2.1 w.2) W3x :=
  cd3_Kk isOpen_W3x L_W3x (cd_k cd_th3x sin_ne_W3x) cd_L3x contDiffOn_snd

theorem cdW3 : ContDiffOn ℝ 1
    (fun w : (ℝ × ℝ × ℝ) × ℝ => Wk (-cos w.1.1 / sin w.1.1) w.1.2.1 w.2) W3x :=
  cd3_Wk isOpen_W3x L_W3x (cd_k cd_th3x sin_ne_W3x) cd_L3x contDiffOn_snd

theorem cdP3 : ContDiffOn ℝ 1
    (fun w : (ℝ × ℝ × ℝ) × ℝ => Pk (-cos w.1.1 / sin w.1.1) w.1.2.1 w.2) W3x :=
  cd3_Pk isOpen_W3x L_W3x (cd_k cd_th3x sin_ne_W3x) cd_L3x contDiffOn_snd

theorem cd3_Mden :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ × ℝ => Mden (-cos z.1) (sin z.1) z.2.1 z.2.2) W3 := by
  unfold Mden
  have h : ContDiffOn ℝ 1 (fun w : (ℝ × ℝ × ℝ) × ℝ =>
      Kk (-cos w.1.1 / sin w.1.1) w.1.2.1 w.2 * ee (-cos w.1.1) (sin w.1.1) w.2) W3x :=
    cdK3.mul (cd_ee (cd_a cd_th3x) (cd_s cd_th3x) sin_ne_W3x contDiffOn_snd)
  exact (cd_s cd_th3).sub ((contDiffOn_const.div (contDiffOn_const.mul (cd_s cd_th3))
    fun z hz => mul_ne_zero two_ne_zero (sin_ne_W3 z hz)).mul
    (contDiffOn_integral_param isOpen_W3 h contDiffOn_const cd_d3))

/-- The open set where Lemma 16.1.1's denominator `s D∗` does not vanish. -/
def UL3 : Set (ℝ × ℝ × ℝ) :=
  W3 ∩ (fun z : ℝ × ℝ × ℝ => Mden (-cos z.1) (sin z.1) z.2.1 z.2.2) ⁻¹' {0}ᶜ

theorem isOpen_UL3 : IsOpen UL3 :=
  cd3_Mden.continuousOn.isOpen_inter_preimage isOpen_W3 isOpen_compl_singleton

theorem UL3_sub : UL3 ⊆ W3 := inter_subset_left

theorem sin_ne_UL3 : ∀ z ∈ UL3, sin z.1 ≠ 0 := fun z hz => sin_ne_W3 z (UL3_sub hz)

theorem UL3x_sub : UL3 ×ˢ (univ : Set ℝ) ⊆ W3x := prod_mono UL3_sub subset_rfl

/-- **The solution of the moment equations is `C¹` in `(θ, L, d)`** (Section 16.2). -/
theorem cd3_uSol :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ × ℝ => uSol (-cos z.1) (sin z.1) z.2.1 z.2.2) UL3 := by
  unfold uSol
  exact (cd3_Rsp isOpen_UL3 (G := fun z => Kk (-cos z.1 / sin z.1) z.2.1)
    ((cd_a cd_th3).mono UL3_sub) ((cd_s cd_th3).mono UL3_sub) sin_ne_UL3 (cdK3.mono UL3x_sub)
    (cd_d3.mono UL3_sub) contDiffOn_const (cd_L3.mono UL3_sub)).neg.div
    (cd3_Mden.mono UL3_sub) fun z hz => hz.2

theorem cd3_vSol :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ × ℝ => vSol (-cos z.1) (sin z.1) z.2.1 z.2.2) UL3 := by
  unfold vSol
  exact contDiffOn_const.sub (cd3_Rsp isOpen_UL3 (G := fun z => Wk (-cos z.1 / sin z.1) z.2.1)
    ((cd_a cd_th3).mono UL3_sub) ((cd_s cd_th3).mono UL3_sub) sin_ne_UL3 (cdW3.mono UL3x_sub)
    (cd_d3.mono UL3_sub) cd3_uSol (cd_L3.mono UL3_sub))

theorem cd3_VSol :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ × ℝ => VSol (-cos z.1) (sin z.1) z.2.1 z.2.2) UL3 := by
  unfold VSol
  exact contDiffOn_const.add (cd3_Rsp isOpen_UL3 (G := fun z => Pk (-cos z.1 / sin z.1) z.2.1)
    ((cd_a cd_th3).mono UL3_sub) ((cd_s cd_th3).mono UL3_sub) sin_ne_UL3 (cdP3.mono UL3x_sub)
    (cd_d3.mono UL3_sub) cd3_uSol (cd_L3.mono UL3_sub))

/-- The first arm at the cut, `X(d)`. -/
theorem cd3_Xd :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ × ℝ => Xs (-cos z.1) (sin z.1) z.2.1 z.2.2 z.2.2) UL3 := by
  unfold Xs Xu
  have ha := (cd_a cd_th3).mono UL3_sub
  have hs := (cd_s cd_th3).mono UL3_sub
  exact (cd3_uSol.mul (cd_ee ha hs sin_ne_UL3 (cd_d3.mono UL3_sub))).add
    (cd_X0 isOpen_UL3 ha hs sin_ne_UL3 (cd_d3.mono UL3_sub))

/-! ## The gap and the cut residual in `(θ, L, d)` -/

/-- The arm gap `𝒟 = V − X(d)` at `z = (θ, L, d)`. -/
def gap3 (z : ℝ × ℝ × ℝ) : ℝ := L1631G.gapQ z.2.1 (z.1, z.2.2)

/-- The residual of the Gerver cut equation `d + 2Φ(θ, L, d) + L − θ` at `z = (θ, L, d)`. -/
def cut3 (z : ℝ × ℝ × ℝ) : ℝ := L1631G.cutRes z.2.1 (z.1, z.2.2)

theorem mem_UL3 {θ L d : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
    (hd : d ∈ Icc 0 L) : ((θ, L, d) : ℝ × ℝ × ℝ) ∈ UL3 := by
  have h := mem_Ud hθ hL0 hL hd
  exact ⟨⟨h.1.1, ⟨hL0, by linarith [θ₂_lt_two, pi_gt_three]⟩, trivial⟩, h.2⟩

theorem diffAt_of_UL3 {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f UL3) {z : ℝ × ℝ × ℝ}
    (hz : z ∈ UL3) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (isOpen_UL3.mem_nhds hz)).differentiableAt (by norm_num)

/-- **The gap is differentiable in `(θ, L, d)`.** -/
theorem diff_gap3 {θ L d : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
    (hd : d ∈ Icc 0 L) : DifferentiableAt ℝ gap3 (θ, L, d) := by
  have hz := mem_UL3 hθ hL0 hL hd
  exact (diffAt_of_UL3 cd3_VSol hz).sub (diffAt_of_UL3 cd3_Xd hz)

/-- **The cut residual is differentiable in `(θ, L, d)`.** -/
theorem diff_cut3 {θ L d : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
    (hd : d ∈ Icc 0 L) : DifferentiableAt ℝ cut3 (θ, L, d) := by
  have hz := mem_UL3 hθ hL0 hL hd
  have hu := diffAt_of_UL3 cd3_uSol hz
  have hv := diffAt_of_UL3 cd3_vSol hz
  have hA : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ => AT z.2.1 z.2.2 z.1) (θ, L, d) := by
    have e : (fun z : ℝ × ℝ × ℝ => AT z.2.1 z.2.2 z.1) = fun z : ℝ × ℝ × ℝ =>
        1 / 2 + -cos z.1 + sin z.1 * (sin z.1 * uSol (-cos z.1) (sin z.1) z.2.1 z.2.2) := rfl
    rw [e]; fun_prop
  have hB : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ => BT z.2.1 z.2.2 z.1) (θ, L, d) := by
    have e : (fun z : ℝ × ℝ × ℝ => BT z.2.1 z.2.2 z.1) = fun z : ℝ × ℝ × ℝ =>
        sin z.1 * (1 + vSol (-cos z.1) (sin z.1) z.2.1 z.2.2) -
          -cos z.1 * (sin z.1 * uSol (-cos z.1) (sin z.1) z.2.1 z.2.2) := rfl
    rw [e]; fun_prop
  obtain ⟨-, -, -, -, -, -, hA1, hB2, -⟩ := phase_static hθ hL0 hL hd
  have hs := (prm_of hθ hL0 hL).s_pos
  have hP := differentiableAt_phiOf₂ hA hB hA1.le (by simp only; linarith)
  have e : cut3 = fun z : ℝ × ℝ × ℝ =>
      z.2.2 + 2 * phiOf (AT z.2.1 z.2.2 z.1) (BT z.2.1 z.2.2 z.1) + z.2.1 - z.1 := rfl
  rw [e]
  have h1 : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ => z.2.2) (θ, L, d) := by fun_prop
  have h2 : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ => z.2.1) (θ, L, d) := by fun_prop
  exact ((h1.add (hP.const_mul 2)).add h2).sub differentiableAt_fst

end AngledSofa.Paper.L1631J
