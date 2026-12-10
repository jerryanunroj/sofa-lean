import SofaProof.Obtuse.PatternI.C2063LayA

/-!
# Theorem 20.6.3: the outer layer limit

The proof of Theorem 20.6.3 ("The speed of the boundary"): "Fix `o ∈ int K`. [...] Consequently
the polar area element of the added or removed layer, divided by `|d − 1|`, tends to
`w(n) dH¹(p)`. The uniform bounds permit dominated convergence after restricting this layer to
the complement of the fixed niche". For the outward variation only the lower bound is needed, and
Fatou's lemma suffices: `V'_+(1)` is at least the length of the boundary points above the floor
whose outer side survives on the ray from `o`.

## Main statements

* `layerOut2063 : LayerOut2063`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal NNReal

namespace L2063

open A2063 J2063 G2063

variable {θ : ℝ} {K : Set ℝ²}

/-- The outer layer in polar coordinates. -/
def Sout (θ : ℝ) (K : Set ℝ²) (o : ℝ²) (d : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Gset K ∧ 0 < p.2 ∧ Psi (gamC K) o p ∈ (Kd θ K d \ K) \ nicheI θ K}

theorem measurableSet_Sout (hK : IsCapI θ K) (hint : (interior K).Nonempty) (o : ℝ²) (d : ℝ) :
    MeasurableSet (Sout θ K o d) := by
  have hne := hK.nonempty
  refine ((measurableSet_Gset hK.isCompact hK.convex hint).preimage measurable_fst).inter
    ((measurableSet_Ioi.preimage measurable_snd).inter ?_)
  refine ((((T2063.isClosed_Kd θ K d).measurableSet.diff
    hK.isCompact.isClosed.measurableSet).diff (isOpen_nicheI θ K).measurableSet)).preimage ?_
  exact (continuous_Psi hK.isCompact hne o).measurable

/-- `V(d) − V(1) ≥ |Ψ(S_d)| = ∫ sec` for `d ≥ 1`. -/
theorem lintegral_sec_le (hK : IsCapI θ K) (hθ : 0 ≤ θ) {o : ℝ²} (ho : o ∈ interior K) {d : ℝ}
    (hd : 1 ≤ d) : ∫⁻ x, sec (Sout θ K o d) K o x ≤ Vd θ K d - Vd θ K 1 := by
  have hint : (interior K).Nonempty := ⟨o, ho⟩
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hS := measurableSet_Sout hK hint o d
  rw [← lintegral_eq hKc hne o hS]
  change ∫⁻ p in Sout θ K o d, ENNReal.ofReal ((1 + p.2) * |⟪gamC K p.1 - o, u (phiM K p.1)⟫|)
    ≤ _
  rw [← volume_image_eq (γ := gamC K) (o := o) (φ := phiM K) hS
    (fun p hp => hasDerivAt_of_mem hKc hK.convex hint hp.1)
    (fun p hp => by linarith [hp.2.1])
    (injOn_Psi hKc hK.convex hint ho fun p hp => ⟨hp.1, by linarith [hp.2.1]⟩)]
  have himg : Psi (gamC K) o '' Sout θ K o d ⊆ (Kd θ K d \ K) \ nicheI θ K := by
    rintro _ ⟨p, hp, rfl⟩; exact hp.2.2
  refine (measure_mono himg).trans ?_
  unfold Vd
  rw [T2063.Kd_one hK hθ, ← measure_sdiff (μ := volume) (s₁ := Kd θ K d \ nicheI θ K)
    (s₂ := K \ nicheI θ K) (fun z hz => ⟨K_subset_Kd hK hd hz.1, hz.2⟩)
    (hKc.isClosed.measurableSet.diff (isOpen_nicheI θ K).measurableSet).nullMeasurableSet
    (ne_top_of_le_ne_top hKc.measure_lt_top.ne (measure_mono sdiff_subset))]
  refine measure_mono fun z hz => ⟨⟨hz.1.1, hz.2⟩, fun h => hz.1.2 h.1⟩

/-- **The pointwise lower bound**: at a good parameter `x` with `γ(x)` above the floor and its
outer side surviving, `sec_{S_d}(x) ≥ r (d − 1)` for `d > 1` close to `1`, for every `r < 1`. -/
theorem sec_ge_out (hK : IsCapI θ K) {o : ℝ²} (ho : o ∈ interior K) {x : ℝ} (hx : x ∈ Gset K)
    (hout : gamC K x ∈ outSide θ K o) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ δ > 0, ∀ d, 1 < d → d < 1 + δ →
      ENNReal.ofReal (r * (d - 1)) ≤ sec (Sout θ K o d) K o x := by
  have hint : (interior K).Nonempty := ⟨o, ho⟩
  have hKc := hK.isCompact
  have hxI := Gset_subset_Iarc hx
  set w := ⟪gamC K x - o, u (phiM K x)⟫ with hw
  have hw0 : 0 < w := speed_pos hKc hK.convex hint ho hxI
  have ha : 0 < w / r := div_pos hw0 hr0
  have hu : ∀ ψ ∈ Jθ θ, gamC K x ∈ edge K ψ → ⟪gamC K x - o, u ψ⟫ < w / r := by
    intro ψ _ hψ
    rw [normal_of_mem hKc hK.convex hint hx hψ, ← hw, lt_div_iff₀ hr0]
    nlinarith
  obtain ⟨δ, hδ, hmem⟩ := out_mem hK ho hout ha hu
  refine ⟨δ, hδ, fun d hd1 hd2 => ?_⟩
  have h := sec_ge (K := K) (S := Sout θ K o d) (o := o) (x := x) (a := 0) (b := (d - 1) / (w / r))
    (c := ENNReal.ofReal w) fun s hs => ?_
  · refine le_trans (le_of_eq ?_) h
    rw [← ENNReal.ofReal_mul hw0.le, sub_zero]
    congr 1
    field_simp
  · refine ⟨⟨hx, hs.1, ?_⟩, ?_⟩
    · rw [Psi_eq]; exact hmem d hd1 hd2 s hs.1 hs.2
    · refine ENNReal.ofReal_le_ofReal ?_
      show w ≤ (1 + s) * |w|
      rw [abs_of_pos hw0]
      nlinarith [hs.1]

/-- **The outer layer limit** (proof of Theorem 20.6.3): for every `c` below the length of the
boundary points above the floor whose outer side survives on the ray from `o`,
`V(d) − V(1) ≥ c (d − 1)` for `d > 1` close to `1`. -/
theorem layerOut2063 : LayerOut2063 := by
  intro θ h0 h1 K hK hg harea hlen
  have hπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  obtain ⟨o, ho⟩ := interior_nonempty hK h0 hπ harea
  have hint : (interior K).Nonempty := ⟨o, ho⟩
  have hKc := hK.isCompact
  have hne := hK.nonempty
  refine ⟨o, ho, fun c hc => ?_⟩
  by_contra hcon
  have hfr : ∃ᶠ d in 𝓝[>] (1 : ℝ), 1 < d ∧ Vd θ K d - Vd θ K 1 < c * ENNReal.ofReal (d - 1) :=
    ((Filter.not_eventually.1 hcon).and_eventually self_mem_nhdsWithin).mono
      fun d h => ⟨h.2, not_le.1 h.1⟩
  obtain ⟨dn, hdn, hP⟩ := exists_seq_forall_of_frequently hfr
  set f : ℕ → ℝ → ℝ≥0∞ := fun n x =>
    ENNReal.ofReal (1 / (dn n - 1)) * sec (Sout θ K o (dn n)) K o x with hf
  have hfm : ∀ n, Measurable (f n) := fun n =>
    (measurable_sec hKc hne o (measurableSet_Sout hK hint o (dn n))).const_mul _
  -- each integral is below `c`
  have hI : ∀ n, ∫⁻ x, f n x < c := by
    intro n
    obtain ⟨hd1, hlt⟩ := hP n
    have hpos : 0 < dn n - 1 := by linarith
    rw [lintegral_const_mul _ (measurable_sec hKc hne o (measurableSet_Sout hK hint o (dn n)))]
    have hk0 : ENNReal.ofReal (1 / (dn n - 1)) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    calc ENNReal.ofReal (1 / (dn n - 1)) * ∫⁻ x, sec (Sout θ K o (dn n)) K o x
        ≤ ENNReal.ofReal (1 / (dn n - 1)) * (Vd θ K (dn n) - Vd θ K 1) :=
          by gcongr; exact lintegral_sec_le hK hθ0 ho hd1.le
      _ < ENNReal.ofReal (1 / (dn n - 1)) * (c * ENNReal.ofReal (dn n - 1)) :=
          ENNReal.mul_lt_mul_right hk0 ENNReal.ofReal_ne_top hlt
      _ = c := by
          rw [mul_comm c, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            one_div_mul_cancel hpos.ne', ENNReal.ofReal_one, one_mul]
  -- the pointwise limit
  have hlim : ∀ x ∈ Gset K, gamC K x ∈ outSide θ K o →
      1 ≤ liminf (fun n => f n x) atTop := by
    intro x hx hout
    by_contra hlt
    obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
    have hr1' : r < 1 := by
      rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos] at hr2
    have hrpos : 0 < r := ENNReal.ofReal_pos.1 (lt_of_le_of_lt bot_le hr1)
    obtain ⟨δ, hδ, hb⟩ := sec_ge_out hK ho hx hout hrpos hr1'
    have hev : ∀ᶠ n in atTop, ENNReal.ofReal r ≤ f n x := by
      filter_upwards [hdn (Ioo_mem_nhdsGT (by linarith : (1 : ℝ) < 1 + δ))] with n hn
      have hpos : 0 < dn n - 1 := by linarith [hn.1]
      have : ENNReal.ofReal (1 / (dn n - 1)) * ENNReal.ofReal (r * (dn n - 1)) ≤ f n x := by
        simp only [hf]; gcongr; exact hb (dn n) hn.1 hn.2
      refine le_trans (le_of_eq ?_) this
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    exact absurd (le_liminf_of_le (by isBoundedDefault) hev) (not_le.2 hr1)
  -- conclude with Fatou
  set T := {x | x ∈ Gset K ∧ 1 ≤ liminf (fun n => f n x) atTop} with hT
  have hTm : MeasurableSet T :=
    (measurableSet_Gset hKc hK.convex hint).inter
      (measurableSet_le measurable_const (Measurable.liminf hfm))
  have hcov : outSide θ K o ⊆ gamC K '' T ∪ gamC K '' (Iarc K \ Gset K) := by
    intro p hp
    obtain ⟨x, hxI, rfl⟩ := frontier_subset hK hθ0 hπ hint hp.1
    by_cases hxG : x ∈ Gset K
    · exact Or.inl ⟨x, ⟨hxG, hlim x hxG hp⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hxI, hxG⟩, rfl⟩
  have hTI : T ⊆ Iarc K := fun x hx => Gset_subset_Iarc hx.1
  have hbound : Measure.hausdorffMeasure 1 (outSide θ K o) ≤ c := by
    calc Measure.hausdorffMeasure 1 (outSide θ K o)
        ≤ Measure.hausdorffMeasure 1 (gamC K '' T) +
            Measure.hausdorffMeasure 1 (gamC K '' (Iarc K \ Gset K)) :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ ≤ volume T + volume (Iarc K \ Gset K) :=
          add_le_add (hausdorff_image_le hKc hne hTI) (hausdorff_image_le hKc hne sdiff_subset)
      _ = volume T := by rw [volume_Iarc_diff_Gset hKc hK.convex hint, add_zero]
      _ ≤ volume {x | 1 ≤ liminf (fun n => f n x) atTop} := measure_mono fun x hx => hx.2
      _ ≤ ∫⁻ x, liminf (fun n => f n x) atTop := by
          have := mul_meas_ge_le_lintegral₀ (μ := volume)
            (Measurable.liminf hfm).aemeasurable 1
          rwa [one_mul] at this
      _ ≤ liminf (fun n => ∫⁻ x, f n x) atTop := lintegral_liminf_le hfm
      _ ≤ c := liminf_le_of_frequently_le' (Frequently.of_forall fun n => (hI n).le)
  exact absurd hc (not_lt.2 hbound)

end L2063

end AngledSofa.Obtuse.PatternI.C2076
