import SofaProof.Paper.Ch08_T834
import SofaProof.Paper.Ch08_P841Cap
import SofaProof.Acute.SupportArea

/-!
# Proposition 8.4.2 (Stationarity)

Fix `0 < ω ≤ θ < π/2` and `ε = θ − ω` (the standing assumptions of Sections 8.3 and 8.4). The
functional (8.5) is `FnP.PhiP θ ω`. Its expansion (8.6) at `z₀ = (a, b)` has the linear part
`DΦ(z₀)[L] = thm834DPhi θ ω a b x y` (`Ch08_T834.lean`), for `L = (x, y)`.

**Proposition 8.4.2 (Stationarity).** For every `L ∈ D₀`, the support data `(a*, b*)` of `K_{θ,ω}`
satisfy `DΦ(a*, b*)[L] = 0`.

Here `K_{θ,ω} = cap841K θ ω` is the stationary cap of Proposition 8.4.1 (`Ch08_P841Cap.lean`),
`a* = h_K ∘ α = Acute.suppA θ K` and `b* = h_K ∘ β = Acute.suppB K`. As in Theorem 8.3.4
(`thm834`), `L = (x, y) ∈ D₀` means Lipschitz `x, y` with `x(ω) = y(0) = 0`. The functions are
taken on all of `ℝ`: a Lipschitz function on `[0, ω]` extends to one on `ℝ`, and only its values
on `[0, ω]` enter `DΦ`. The support functions `a*`, `b*` are Lipschitz on `ℝ`
(`Acute.lipschitzWith_suppA`, `Acute.lipschitzWith_suppB`).

## Proof

The printed proof reads off the vanishing of (8.9) from the Euler–Lagrange equations and the
natural boundary conditions, which hold for the support data of `K_{θ,ω}` (Proposition 8.4.1).
In Lean these equations (`Fn.el_A`, `Fn.el_B`, `Fn.bc_zero`, `Fn.bc_self`, `FnP.elP_A`,
`FnP.elP_B`, `FnP.bcP_zero`, `FnP.bcP_end`) were integrated once and for all in the exact
identity of Theorem 8.4.5(a) in support data (`Fn.Phi_eq` for `ω = θ`, `FnP.PhiP_eq` for
`ω < θ`), whose proof (`Fn.lagr_identity`) absorbs the linear terms (8.9) into a boundary
function. We combine it with the exact expansion (8.6) and Theorem 8.3.4
(`thm834_expand_eq`): with `F(L) = ½ ∫_0^ω (f_L² + m_L²)`,

  `Φ(a* + L) = Φ(a*) + DΦ(a*)[L] − F(L)` and `Φ(a* + L) = Φ(a*) − F(L)`,

because the squares of the identity of Theorem 8.4.5(a) at `a* + L` are those of `L`, and they
vanish at `a*`. Hence `DΦ(a*)[L] = 0`. No step uses Proposition 8.4.2 or Theorem 8.4.5 of the
paper, so the argument is not circular.

* `prop842_partial`: `0 < ω < θ < π/2`;
* `prop842_full`: `ω = θ`, `0 < θ < π/2`;
* `prop842`: **Proposition 8.4.2** as printed, `0 < ω ≤ θ < π/2`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set MeasureTheory Filter Topology intervalIntegral Sofa
open AngledSofa.Acute
open scoped Interval

variable {θ ω : ℝ}

/-- An interior point of `[0, ω]`: a function that agrees with a differentiable one on `[0, ω]`
has the same derivative at `t ∈ (0, ω)`. -/
theorem prop842_hasDerivAt_of_eqOn {f g : ℝ → ℝ} {g' : ℝ} {t : ℝ} (ht : t ∈ Ioo 0 ω)
    (hfg : ∀ s ∈ Icc 0 ω, f s = g s) (hg : HasDerivAt g g' t) : HasDerivAt f g' t :=
  hg.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
    fun s hs => hfg s (Ioo_subset_Icc_self hs))

/-- Almost every point of `Ι 0 ω` with `0 ≤ ω` lies in `(0, ω)`. -/
theorem prop842_ae_Ioo (hω : 0 ≤ ω) : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) ω → t ∈ Ioo 0 ω := by
  have hb : ∀ᵐ t ∂volume, t ∉ ({ω} : Set ℝ) := (Set.countable_singleton ω).ae_notMem volume
  filter_upwards [hb] with t htb ht
  rw [uIoc_of_le hω] at ht
  exact ⟨ht.1, lt_of_le_of_ne ht.2 (by simpa using htb)⟩

/-- **Proposition 8.4.2** for a partial turn, `0 < ω < θ < π/2`. -/
theorem prop842_partial (hω0 : 0 < ω) (hωθ : ω < θ) (hθ : θ < π / 2) {x y : ℝ → ℝ}
    {Lx Ly : NNReal} (hx : LipschitzWith Lx x) (hy : LipschitzWith Ly y) (hxω : x ω = 0)
    (hy0 : y 0 = 0) :
    thm834DPhi θ ω (suppA θ (cap841K θ ω)) (suppB (cap841K θ ω)) x y = 0 := by
  set K := cap841K θ ω with hKdef
  have hKc : IsCompact K := cap841_isCompact hθ hω0 hωθ.le
  have hne : K.Nonempty := cap841_nonempty hθ hω0 hωθ.le
  set a := suppA θ K with hadef
  set b := suppB K with hbdef
  obtain ⟨La, ha⟩ := lipschitzWith_suppA hKc hne θ
  obtain ⟨Lb, hb⟩ := lipschitzWith_suppB hKc hne
  have hdata : ∀ t ∈ Icc 0 ω, a t = 1 + FnP.AsP θ ω t ∧ b t = 1 + FnP.BsP θ ω t :=
    fun t ht => cap841_supportData_partial hθ hω0 hωθ ht
  have ha1 : a ω = 1 := cap841_supportFn_end hθ hω0 hωθ.le
  have hb1 : b 0 = 1 := by
    show supportFn K (be 0) = 1
    rw [be_zero]; exact cap841_supportFn_top hθ hω0 hωθ.le
  have hda : ∀ t ∈ Ioo 0 ω, HasDerivAt a (FnP.AsdP θ ω t) t := fun t ht =>
    prop842_hasDerivAt_of_eqOn ht (fun s hs => (hdata s hs).1)
      ((FnP.hasDerivAt_AsP t).const_add 1)
  have hdb : ∀ t ∈ Ioo 0 ω, HasDerivAt b (FnP.BsdP θ ω t) t := fun t ht =>
    prop842_hasDerivAt_of_eqOn ht (fun s hs => (hdata s hs).2)
      ((FnP.hasDerivAt_BsP t).const_add 1)
  -- the expansion (8.6) with Theorem 8.3.4
  have hE := thm834_expand_eq hω0 hωθ.le hθ ha hb hx hy hxω hy0
  -- the identity of Theorem 8.4.5(a) at `a* + L` and at `a*`
  have hP1 := FnP.PhiP_eq hω0 hωθ hθ (ha.add hx) (hb.add hy)
    (show a ω + x ω = 1 by rw [ha1, hxω, add_zero])
    (show b 0 + y 0 = 1 by rw [hb1, hy0, add_zero])
  have hP0 := FnP.PhiP_eq hω0 hωθ hθ ha hb ha1 hb1
  have hI1 : ∫ t in (0 : ℝ)..ω, (FnP.fLP θ ω (fun t => a t + x t) (fun t => b t + y t) t ^ 2 +
      FnP.mLP θ ω (fun t => b t + y t) t ^ 2) =
      ∫ t in (0 : ℝ)..ω, (thm834fL θ x y t ^ 2 + thm834mL θ ω y t ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [prop842_ae_Ioo hω0.le, hx.ae_differentiableAt, hy.ae_differentiableAt]
      with t hI h1 h2 ht
    have ht' := hI ht
    have htI := Ioo_subset_Icc_self ht'
    have dA : deriv (fun t => a t + x t) t = FnP.AsdP θ ω t + deriv x t :=
      ((hda t ht').add h1.hasDerivAt).deriv
    have dB : deriv (fun t => b t + y t) t = FnP.BsdP θ ω t + deriv y t :=
      ((hdb t ht').add h2.hasDerivAt).deriv
    simp only [FnP.fLP, FnP.mLP, FnP.xDP, FnP.yDP, thm834fL, thm834mL, dA, dB,
      (hdata t htI).1, (hdata t htI).2]
    ring
  have hI0 : ∫ t in (0 : ℝ)..ω, (FnP.fLP θ ω a b t ^ 2 + FnP.mLP θ ω b t ^ 2) = 0 := by
    refine (intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans intervalIntegral.integral_zero
    filter_upwards [prop842_ae_Ioo hω0.le] with t hI ht
    have ht' := hI ht
    have htI := Ioo_subset_Icc_self ht'
    simp only [FnP.fLP, FnP.mLP, FnP.xDP, FnP.yDP, (hda t ht').deriv, (hdb t ht').deriv,
      (hdata t htI).1, (hdata t htI).2]
    ring
  rw [hI1] at hP1
  rw [hI0] at hP0
  linarith

/-- **Proposition 8.4.2** for a full turn, `ω = θ`, `0 < θ < π/2`. -/
theorem prop842_full (hθ0 : 0 < θ) (hθ : θ < π / 2) {x y : ℝ → ℝ}
    {Lx Ly : NNReal} (hx : LipschitzWith Lx x) (hy : LipschitzWith Ly y) (hxω : x θ = 0)
    (hy0 : y 0 = 0) :
    thm834DPhi θ θ (suppA θ (cap841K θ θ)) (suppB (cap841K θ θ)) x y = 0 := by
  set K := cap841K θ θ with hKdef
  have hKc : IsCompact K := cap841_isCompact hθ hθ0 le_rfl
  have hne : K.Nonempty := cap841_nonempty hθ hθ0 le_rfl
  set a := suppA θ K with hadef
  set b := suppB K with hbdef
  obtain ⟨La, ha⟩ := lipschitzWith_suppA hKc hne θ
  obtain ⟨Lb, hb⟩ := lipschitzWith_suppB hKc hne
  have hdata : ∀ t ∈ Icc 0 θ, a t = 1 + Fn.As θ t ∧ b t = 1 + Fn.Bs θ t :=
    fun t ht => cap841_supportData_full hθ0 hθ ht
  have ha1 : a θ = 1 := cap841_supportFn_end hθ hθ0 le_rfl
  have hb1 : b 0 = 1 := by
    show supportFn K (be 0) = 1
    rw [be_zero]; exact cap841_supportFn_top hθ hθ0 le_rfl
  have hda : ∀ t ∈ Ioo 0 θ, HasDerivAt a (Fn.Asd θ t) t := fun t ht =>
    prop842_hasDerivAt_of_eqOn ht (fun s hs => (hdata s hs).1)
      ((Fn.hasDerivAt_As t).const_add 1)
  have hdb : ∀ t ∈ Ioo 0 θ, HasDerivAt b (Fn.Bsd θ t) t := fun t ht =>
    prop842_hasDerivAt_of_eqOn ht (fun s hs => (hdata s hs).2)
      ((Fn.hasDerivAt_Bs t).const_add 1)
  have hE := thm834_expand_eq hθ0 le_rfl hθ ha hb hx hy hxω hy0
  have hP1 := Fn.Phi_eq hθ0 hθ (ha.add hx) (hb.add hy)
    (show a θ + x θ = 1 by rw [ha1, hxω, add_zero])
    (show b 0 + y 0 = 1 by rw [hb1, hy0, add_zero])
  have hP0 := Fn.Phi_eq hθ0 hθ ha hb ha1 hb1
  have hI1 : ∫ t in (0 : ℝ)..θ, (Fn.fL θ (fun t => a t + x t) (fun t => b t + y t) t ^ 2 +
      Fn.mL θ (fun t => b t + y t) t ^ 2) =
      ∫ t in (0 : ℝ)..θ, (thm834fL θ x y t ^ 2 + thm834mL θ θ y t ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [prop842_ae_Ioo hθ0.le, hx.ae_differentiableAt, hy.ae_differentiableAt]
      with t hI h1 h2 ht
    have ht' := hI ht
    have htI := Ioo_subset_Icc_self ht'
    have dA : deriv (fun t => a t + x t) t = Fn.Asd θ t + deriv x t :=
      ((hda t ht').add h1.hasDerivAt).deriv
    have dB : deriv (fun t => b t + y t) t = Fn.Bsd θ t + deriv y t :=
      ((hdb t ht').add h2.hasDerivAt).deriv
    simp only [Fn.fL, Fn.mL, Fn.xD, Fn.yD, thm834fL, thm834mL, FnP.cotE, sub_self, add_zero,
      dA, dB, (hdata t htI).1, (hdata t htI).2]
    ring
  have hI0 : ∫ t in (0 : ℝ)..θ, (Fn.fL θ a b t ^ 2 + Fn.mL θ b t ^ 2) = 0 := by
    refine (intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans intervalIntegral.integral_zero
    filter_upwards [prop842_ae_Ioo hθ0.le] with t hI ht
    have ht' := hI ht
    have htI := Ioo_subset_Icc_self ht'
    simp only [Fn.fL, Fn.mL, Fn.xD, Fn.yD, (hda t ht').deriv, (hdb t ht').deriv,
      (hdata t htI).1, (hdata t htI).2]
    ring
  have ePhi : ∀ a' b' : ℝ → ℝ, FnP.PhiP θ θ a' b' = Fn.Phi θ a' b' := fun a' b' => by
    simp only [FnP.PhiP, Fn.Phi, FnP.ZP, sub_self, zero_div, tan_zero, add_zero]
  rw [hI1] at hP1
  rw [hI0] at hP0
  rw [ePhi, ePhi] at hE
  linarith

/-- **Proposition 8.4.2 (Stationarity).** Let `0 < ω ≤ θ < π/2`. For every `L = (x, y) ∈ D₀`
(Lipschitz `x, y` with `x(ω) = y(0) = 0`), the support data `(a*, b*)` of `K_{θ,ω}`
(`a* = h_K ∘ α`, `b* = h_K ∘ β`, `K = cap841K θ ω`) satisfy `DΦ(a*, b*)[L] = 0`. -/
theorem prop842 (hω0 : 0 < ω) (hωθ : ω ≤ θ) (hθ : θ < π / 2) {x y : ℝ → ℝ}
    {Lx Ly : NNReal} (hx : LipschitzWith Lx x) (hy : LipschitzWith Ly y) (hxω : x ω = 0)
    (hy0 : y 0 = 0) :
    thm834DPhi θ ω (suppA θ (cap841K θ ω)) (suppB (cap841K θ ω)) x y = 0 := by
  rcases hωθ.lt_or_eq with hlt | heq
  · exact prop842_partial hω0 hlt hθ hx hy hxω hy0
  · subst heq
    exact prop842_full hω0 hθ hx hy hxω hy0

end AngledSofa.Paper
