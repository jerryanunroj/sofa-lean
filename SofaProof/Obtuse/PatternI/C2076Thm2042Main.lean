import SofaProof.Obtuse.PatternI.C2076Thm2042Dens
import SofaProof.Obtuse.PatternI.C2076Prop2052
import SofaProof.Obtuse.PatternI.Ch20SinThetaC

/-!
# Theorem 20.4.2 (regularity from negligible contact)

We prove `C2076.Thm2042a` and `C2076.Thm2042b` of `C2076Props.lean`.

**(a)** "If `H¹(Γ°_K ∩ cl N(K)) = 0`, then `σ_K` has no atoms at the normals `α(t)`, `β(t)`,
`0 < t < θ`; … `F`, `G` are continuous … and satisfy (19.5); and the refined law holds a.e. on
`(0, θ)`, with (20.6)."

The printed proof: "The length omitted from the two open normal arcs in forming `σ_{K,exp}` is
at most `H¹(Γ°_K ∩ cl N(K)) = 0`. Thus Theorem 20.2.3 applies to the full surface area measure
there. Its bounded density excludes atoms and gives the stated regularity by `a'' + a = ρ_α`,
`b'' + b = ρ_β` and Lemma 7.1.4. … Only the zero case needs explanation. There `F' = 0` almost
everywhere, so (19.5) gives `ρ_α = 1 + G`. The inequality `1 + G ≤ Λ(G)` forces `G ≤ −1/3`."

The steps here:

* the exposed-length bound of `ExpLaw` (Theorem 20.2.3(b)) and the null contact give the length
  hypothesis `Dens.LengthLe` on every closed subarc (`lengthLe_al`, `lengthLe_be`);
* hence `σ_K` is absolutely continuous on the open arcs (`ac_open`) and its density is at most
  `(ρ^exp)⁺` there (`ae_rhoAl_le`, `ae_rhoBe_le`), so the refined law and (20.6) pass from
  `ρ^exp` to `ρ_α`, `ρ_β`;
* `Kin195Open` (proved in `C2076ArmsMain.lean`) gives continuity and (19.5);
* the zero case: `F` is differentiable a.e. with derivative the integrand of (19.5)
  (Lebesgue differentiation), the derivative vanishes at every point of `{F = 0}` that is not
  isolated on the right in that set, and those isolated points are countable.

**(b)** "If (X♮) holds, i.e. `H¹(Γ_K ∩ cl N(K)) = 0`, then moreover `σ_K` has no atoms at
`α(0)`, `β(θ)`: `K` is a regular cap, the refined law and (20.6) hold a.e. on `[0, θ]`, and
`F(0) = G(θ) = c/s²`." "The same measure equality now includes the two end normals, so neither
carries an atom. Groundedness and (19.3)–(19.5) give the endpoint values." The endpoint values
use Lemma 20.5.1 (`V_R ∈ e_K(α(0))`, `V_L ∈ e_K(β(θ))`, `lem2051`).

## Main statements

* `C2076.thm2042a : Thm2042a`;
* `C2076.thm2042b : Thm2042b`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Dens Arms
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-! ## Boundary pieces -/

theorem normPre_mono {V W : Set ℝ} (h : V ⊆ W) : normPre K V ⊆ normPre K W :=
  biUnion_subset_biUnion_left h

/-- `H¹(⋃_V e_K) ≤ σ_{K,exp}(V) + H¹(⋃_V e_K ∩ cl N(K))`. -/
theorem hausdorff_normPre_le (V : Set ℝ) :
    Measure.hausdorffMeasure 1 (normPre K V) ≤
      expLen θ K V + Measure.hausdorffMeasure 1 (normPre K V ∩ closure (nicheI θ K)) := by
  conv_lhs => rw [← sdiff_union_inter (normPre K V) (closure (nicheI θ K))]
  exact measure_union_le _ _

theorem al_image_Icc (θ a b : ℝ) : al θ '' Icc a b = Icc (al θ a) (al θ b) := by
  have e : al θ = fun x => x + (π / 2 - θ) := rfl
  rw [e, image_add_const_Icc]

theorem be_image_Icc (a b : ℝ) : be '' Icc a b = Icc (be a) (be b) := by
  have e : be = fun x => x + π / 2 := rfl
  rw [e, image_add_const_Icc]

/-! ## The length hypothesis from `ExpLaw` -/

/-- **The `α`-arcs**: if the boundary with normals in `α([a₀, b₀])`, `0 ≤ a₀ ≤ b₀ < θ`, meets the
closed niche in a null set, the exposed-length bound of Theorem 20.2.3(b) bounds the full
length there. -/
theorem lengthLe_al {ρ : ℝ → ℝ} (hm : Measurable ρ) (hb : ∃ C, ∀ t, |ρ t| ≤ C)
    (hle : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < θ →
      expLen θ K (al θ '' Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ρ t))
    {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hb₀ : b₀ < θ)
    (hN : Measure.hausdorffMeasure 1 (normPre K (al θ '' Icc a₀ b₀) ∩ closure (nicheI θ K)) = 0) :
    LengthLe K (al θ a₀) (al θ b₀) (fun ψ => ρ (ψ - (π / 2 - θ))) := by
  refine ⟨hm.comp (measurable_sub_const _), ?_, fun x y hx hxy hy => ?_⟩
  · obtain ⟨C, hC⟩ := hb; exact ⟨C, fun t => hC _⟩
  set a := x - (π / 2 - θ)
  set b := y - (π / 2 - θ)
  have hxa : x = al θ a := by simp only [al, a]; ring
  have hyb : y = al θ b := by simp only [al, b]; ring
  have hx' : a₀ ≤ a := by simp only [al] at hx; simp only [a]; linarith
  have hy' : b ≤ b₀ := by simp only [al] at hy; simp only [b]; linarith
  have hab : a ≤ b := by simp only [a, b]; linarith
  have hsub : al θ '' Icc a b ⊆ al θ '' Icc a₀ b₀ := image_mono (Icc_subset_Icc hx' hy')
  have hN' : Measure.hausdorffMeasure 1 (normPre K (al θ '' Icc a b) ∩ closure (nicheI θ K)) = 0 :=
    measure_mono_null (inter_subset_inter_left _ (normPre_mono hsub)) hN
  have hI : ∫ s in x..y, ρ (s - (π / 2 - θ)) = ∫ t in a..b, ρ t :=
    intervalIntegral.integral_comp_sub_right ρ (π / 2 - θ)
  rw [hI, hxa, hyb, ← al_image_Icc]
  refine (hausdorff_normPre_le (θ := θ) _).trans ?_
  rw [hN', add_zero]
  exact hle a b (ha₀.trans hx') hab (hy'.trans_lt hb₀)

/-- **The `β`-arcs**: as `lengthLe_al`, for normals in `β([a₀, b₀])`, `0 < a₀ ≤ b₀ ≤ θ`. -/
theorem lengthLe_be {ρ : ℝ → ℝ} (hm : Measurable ρ) (hb : ∃ C, ∀ t, |ρ t| ≤ C)
    (hle : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ θ →
      expLen θ K (be '' Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ρ t))
    {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : b₀ ≤ θ)
    (hN : Measure.hausdorffMeasure 1 (normPre K (be '' Icc a₀ b₀) ∩ closure (nicheI θ K)) = 0) :
    LengthLe K (be a₀) (be b₀) (fun ψ => ρ (ψ - π / 2)) := by
  refine ⟨hm.comp (measurable_sub_const _), ?_, fun x y hx hxy hy => ?_⟩
  · obtain ⟨C, hC⟩ := hb; exact ⟨C, fun t => hC _⟩
  set a := x - π / 2
  set b := y - π / 2
  have hxa : x = be a := by simp only [be, a]; ring
  have hyb : y = be b := by simp only [be, b]; ring
  have hx' : a₀ ≤ a := by simp only [be] at hx; simp only [a]; linarith
  have hy' : b ≤ b₀ := by simp only [be] at hy; simp only [b]; linarith
  have hab : a ≤ b := by simp only [a, b]; linarith
  have hsub : be '' Icc a b ⊆ be '' Icc a₀ b₀ := image_mono (Icc_subset_Icc hx' hy')
  have hN' : Measure.hausdorffMeasure 1 (normPre K (be '' Icc a b) ∩ closure (nicheI θ K)) = 0 :=
    measure_mono_null (inter_subset_inter_left _ (normPre_mono hsub)) hN
  have hI : ∫ s in x..y, ρ (s - π / 2) = ∫ t in a..b, ρ t :=
    intervalIntegral.integral_comp_sub_right ρ (π / 2)
  rw [hI, hxa, hyb, ← be_image_Icc]
  refine (hausdorff_normPre_le (θ := θ) _).trans ?_
  rw [hN', add_zero]
  exact hle a b (ha₀.trans_le hx') hab (hy'.trans hb₀)

/-! ## Translating the density bound to the time variable -/

theorem ae_comp_add (c : ℝ) {p : ℝ → Prop} (h : ∀ᵐ ψ, p ψ) : ∀ᵐ t, p (t + c) :=
  (measurePreserving_add_right volume c).quasiMeasurePreserving.ae h

/-- The density bound in the time variable: if a.e. `ψ ∈ (lo, hi)` has `dσ/dψ ≤ g(ψ)⁺`, then
a.e. `t` with `t + c ∈ (lo, hi)` has `ρ(t + c) ≤ g(t + c)⁺`. -/
theorem ae_dens_le_of {g : ℝ → ℝ} {lo hi c : ℝ}
    (h : ∀ᵐ ψ, ψ ∈ Ioo lo hi → (sigmaK K).rnDeriv volume ψ ≤ ENNReal.ofReal (max (g ψ) 0)) :
    ∀ᵐ t, t + c ∈ Ioo lo hi → dens K (t + c) ≤ max (g (t + c)) 0 := by
  filter_upwards [ae_comp_add c h] with t ht hmem
  exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) (ht hmem)

/-- A cover of `(0, θ)` by the closed intervals `[θ/(n + 2), θ − θ/(n + 2)]`. -/
theorem exists_mem_Ioo_cover {t : ℝ} (ht : t ∈ Ioo 0 θ) :
    ∃ n : ℕ, θ / (n + 2) < t ∧ t < θ - θ / (n + 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (θ / min t (θ - t))
  have hm : 0 < min t (θ - t) := lt_min ht.1 (by linarith [ht.2])
  have hn2 : θ / min t (θ - t) < (n : ℝ) + 2 := by linarith
  have h1 : θ / (n + 2) < min t (θ - t) := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hm] at hn2
    linarith
  exact ⟨n, h1.trans_le (min_le_left _ _), by linarith [min_le_right t (θ - t)]⟩

theorem cover_le (hθ : 0 < θ) (n : ℕ) : θ / (n + 2) ≤ θ - θ / (n + 2) := by
  have : θ / (n + 2) ≤ θ / 2 := div_le_div_of_nonneg_left hθ.le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
  linarith

theorem cover_pos (hθ : 0 < θ) (n : ℕ) : 0 < θ / (n + 2) := by positivity

theorem cover_lt (hθ : 0 < θ) (n : ℕ) : θ - θ / (n + 2) < θ := by
  linarith [cover_pos hθ n]

/-! ## The zero case -/

/-- **The derivative vanishes on the zero set**: if `F` has derivative `f x` at a.e. `x` of an
interval, then a.e. on that interval `F x = 0` implies `f x = 0`. -/
theorem ae_deriv_eq_zero_of_eq_zero {F f : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ᵐ x, x ∈ Ioo a b → HasDerivAt F (f x) x) :
    ∀ᵐ x, x ∈ Ioo a b → F x = 0 → f x = 0 := by
  set Z := {x | x ∈ Ioo a b ∧ F x = 0}
  have hc : {x | x ∈ Z ∧ 𝓝[Z ∩ Ioi x] x = ⊥}.Countable := countable_setOfPred_isolated_right_within
  filter_upwards [hd, hc.ae_notMem volume] with x hx hbad hxI hF
  have hxZ : x ∈ Z := ⟨hxI, hF⟩
  have hne : (𝓝[Z ∩ Ioi x] x).NeBot := ⟨fun h => hbad ⟨hxZ, h⟩⟩
  have hs := (hasDerivAt_iff_tendsto_slope.1 (hx hxI)).mono_left
    (nhdsWithin_mono x (fun y (hy : y ∈ Z ∩ Ioi x) => (ne_of_gt hy.2 : y ≠ x)))
  have h0 : ∀ᶠ y in 𝓝[Z ∩ Ioi x] x, slope F x y = 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, hy.1.2, hF, sub_self, zero_div]
  exact tendsto_nhds_unique hs (tendsto_const_nhds.congr' (h0.mono fun y hy => hy.symm))

/-- `1 + G ≤ Λ(G)` forces `G ≤ −1/3`. -/
theorem le_neg_third_of_le_lawAbs {G : ℝ} (h : 1 + G ≤ lawAbs G) : G ≤ -(1 / 3) := by
  unfold lawAbs at h
  rcases le_total 0 G with hG | hG
  · rw [abs_of_nonneg hG] at h
    rcases le_total G ((1 + G) / 2) with h' | h'
    · rw [max_eq_right h'] at h; linarith
    · rw [max_eq_left h'] at h; linarith
  · rw [abs_of_nonpos hG] at h
    rcases le_total (-G) ((1 + -G) / 2) with h' | h'
    · rw [max_eq_right h'] at h; linarith
    · rw [max_eq_left h'] at h; linarith

theorem lawAbs_nonneg (x : ℝ) : 0 ≤ lawAbs x := (abs_nonneg x).trans (le_max_left _ _)

theorem lawPlus_nonneg (x : ℝ) : 0 ≤ lawPlus x := (le_max_right x 0).trans (le_max_left _ _)

theorem obtuse_sin_ne (h1 : π / 2 < θ) (h2 : θ < π) : sin θ ≠ 0 := sin_ne_zero_of_obtuse h1 h2

/-- On `(0, θ)`, (19.5) in integrated form makes `F` differentiable a.e., with derivative the
integrand `intF`. -/
theorem ae_hasDerivAt_armF (hKc : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0)
    (hc : 1 + cos θ ≠ 0) (hθ : 0 < θ)
    (hF : ∀ a ∈ Ioo 0 θ, ∀ b ∈ Ioo 0 θ, armF θ K b = armF θ K a + ∫ x in a..b, intF θ K x) :
    ∀ᵐ x, x ∈ Ioo 0 θ → HasDerivAt (armF θ K) (intF θ K x) x := by
  have hm : θ / 2 ∈ Ioo 0 θ := ⟨by linarith, by linarith⟩
  have hLDT := (intervalIntegrable_intF' θ hKc hne 0 θ).ae_hasDerivAt_integral
  filter_upwards [hLDT, ae_intF_eq hKc hne hs hc] with x hx hxe hxI
  have hxI' : x ∈ uIcc 0 θ := by rw [uIcc_of_le hθ.le]; exact Ioo_subset_Icc_self hxI
  have hmI : θ / 2 ∈ uIcc 0 θ := by rw [uIcc_of_le hθ.le]; exact Ioo_subset_Icc_self hm
  have hd := (hx hxI' (θ / 2) hmI).const_add (armF θ K (θ / 2))
  rw [hxe]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
  rw [hF _ hm y hy, integral_intF_eq hKc hne hs hc]

theorem ae_hasDerivAt_armG (hKc : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0)
    (hc : 1 + cos θ ≠ 0) (hθ : 0 < θ)
    (hG : ∀ a ∈ Ioo 0 θ, ∀ b ∈ Ioo 0 θ, armG θ K b = armG θ K a + ∫ x in a..b, intG θ K x) :
    ∀ᵐ x, x ∈ Ioo 0 θ → HasDerivAt (armG θ K) (intG θ K x) x := by
  have hm : θ / 2 ∈ Ioo 0 θ := ⟨by linarith, by linarith⟩
  have hLDT := (intervalIntegrable_intG' θ hKc hne 0 θ).ae_hasDerivAt_integral
  filter_upwards [hLDT, ae_intG_eq hKc hne hs hc] with x hx hxe hxI
  have hxI' : x ∈ uIcc 0 θ := by rw [uIcc_of_le hθ.le]; exact Ioo_subset_Icc_self hxI
  have hmI : θ / 2 ∈ uIcc 0 θ := by rw [uIcc_of_le hθ.le]; exact Ioo_subset_Icc_self hm
  have hd := (hx hxI' (θ / 2) hmI).const_add (armG θ K (θ / 2))
  rw [hxe]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
  rw [hG _ hm y hy, integral_intG_eq hKc hne hs hc]

/-! ## Part (a) -/

theorem rhoAl_nonneg (θ : ℝ) (K : Set ℝ²) (t : ℝ) : 0 ≤ rhoAl θ K t := ENNReal.toReal_nonneg

theorem rhoBe_nonneg (K : Set ℝ²) (t : ℝ) : 0 ≤ rhoBe K t := ENNReal.toReal_nonneg

/-- **Theorem 20.4.2(a)** (regularity from negligible contact). -/
theorem thm2042a : Thm2042a := by
  intro θ h1 hθc K hK hg hexp hnull
  have h2 : θ < π := hθc.trans_lt (θc_lt_θq.trans θq_lt_pi)
  have hθ : 0 < θ := by linarith [pi_pos]
  have hs := sin_ne_zero_of_obtuse h1 h2
  have hc := one_add_cos_ne_zero_of_obtuse h1 h2
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hcv := hK.convex
  obtain ⟨ρa, hma, hba, hlea, hlawa⟩ := hexp.alpha
  obtain ⟨ρb, hmb, hbb, hleb, hlawb⟩ := hexp.beta
  -- the length hypotheses on the closed subarcs
  have hLa : ∀ n : ℕ, LengthLe K (al θ (θ / (n + 2))) (al θ (θ - θ / (n + 2)))
      (fun ψ => ρa (ψ - (π / 2 - θ))) := by
    intro n
    have hV : al θ '' Icc (θ / (n + 2)) (θ - θ / (n + 2)) ⊆ al θ '' Ioo 0 θ ∪ be '' Ioo 0 θ := by
      rintro ψ ⟨t, ht, rfl⟩
      exact Or.inl ⟨t, ⟨(cover_pos hθ n).trans_le ht.1, ht.2.trans_lt (cover_lt hθ n)⟩, rfl⟩
    exact lengthLe_al hma hba hlea (cover_pos hθ n).le (cover_lt hθ n)
      (measure_mono_null (inter_subset_inter_left _ (normPre_mono hV)) hnull)
  have hLb : ∀ n : ℕ, LengthLe K (be (θ / (n + 2))) (be (θ - θ / (n + 2)))
      (fun ψ => ρb (ψ - π / 2)) := by
    intro n
    have hV : be '' Icc (θ / (n + 2)) (θ - θ / (n + 2)) ⊆ al θ '' Ioo 0 θ ∪ be '' Ioo 0 θ := by
      rintro ψ ⟨t, ht, rfl⟩
      exact Or.inr ⟨t, ⟨(cover_pos hθ n).trans_le ht.1, ht.2.trans_lt (cover_lt hθ n)⟩, rfl⟩
    exact lengthLe_be hmb hbb hleb (cover_pos hθ n) (cover_lt hθ n).le
      (measure_mono_null (inter_subset_inter_left _ (normPre_mono hV)) hnull)
  -- no atoms on the open arcs
  have hac : (sigmaK K).restrict (al θ '' Ioo 0 θ ∪ be '' Ioo 0 θ) ≪ volume := by
    refine ac_union (ac_of_subset_iUnion (T := fun n : ℕ =>
        Icc (al θ (θ / (n + 2))) (al θ (θ - θ / (n + 2)))) ?_ fun n =>
        ac_Icc_of_length_le hKc hne hcv (by simp only [al]; linarith [cover_le hθ n]) (hLa n))
      (ac_of_subset_iUnion (T := fun n : ℕ =>
        Icc (be (θ / (n + 2))) (be (θ - θ / (n + 2)))) ?_ fun n =>
        ac_Icc_of_length_le hKc hne hcv (by simp only [be]; linarith [cover_le hθ n]) (hLb n))
    · rintro ψ ⟨t, ht, rfl⟩
      obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioo_cover ht
      exact mem_iUnion.2 ⟨n, by simp only [al, mem_Icc]; constructor <;> linarith⟩
    · rintro ψ ⟨t, ht, rfl⟩
      obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioo_cover ht
      exact mem_iUnion.2 ⟨n, by simp only [be, mem_Icc]; constructor <;> linarith⟩
  -- the density bounds
  have hρa : ∀ᵐ t, t ∈ Ioo 0 θ → rhoAl θ K t ≤ max (ρa t) 0 := by
    have hall := ae_all_iff.2 fun n =>
      ae_dens_le_of (c := π / 2 - θ) (ae_rnDeriv_le_of_length_le hKc hne hcv (hLa n))
    filter_upwards [hall] with t ht htI
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioo_cover htI
    have := ht n ⟨by simp only [al]; linarith, by simp only [al]; linarith⟩
    simpa [rhoAl_eq] using this
  have hρb : ∀ᵐ t, t ∈ Ioo 0 θ → rhoBe K t ≤ max (ρb t) 0 := by
    have hall := ae_all_iff.2 fun n =>
      ae_dens_le_of (c := π / 2) (ae_rnDeriv_le_of_length_le hKc hne hcv (hLb n))
    filter_upwards [hall] with t ht htI
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioo_cover htI
    have := ht n ⟨by simp only [be]; linarith, by simp only [be]; linarith⟩
    simpa [rhoBe_eq] using this
  -- (19.5) on the open interval
  obtain ⟨hcF, hcG, hiA, hiB, hkF, hkG⟩ := kin195Open θ h1 h2 K hK hac
  -- the zero cases
  have hzF : ∀ᵐ t, t ∈ Ioo 0 θ → armF θ K t = 0 → rhoAl θ K t = 1 + armG θ K t := by
    filter_upwards [ae_deriv_eq_zero_of_eq_zero (ae_hasDerivAt_armF hKc hne hs hc hθ hkF)]
      with t ht htI hF0
    have h0 := ht htI hF0
    simp only [intF, hF0, mul_zero, add_zero, div_eq_zero_iff, hs, or_false] at h0
    linarith
  have hzG : ∀ᵐ t, t ∈ Ioo 0 θ → armG θ K t = 0 → rhoBe K t = 1 + armF θ K t := by
    filter_upwards [ae_deriv_eq_zero_of_eq_zero (ae_hasDerivAt_armG hKc hne hs hc hθ hkG)]
      with t ht htI hG0
    have h0 := ht htI hG0
    simp only [intG, hG0, mul_zero, sub_zero, div_eq_zero_iff, hs, or_false] at h0
    linarith
  refine ⟨hK, hg, hac, hcF, hcG, hiA, hiB, hkF, hkG, ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [hρa, hlawa, hzF] with t h1 h2 h3 ht
    obtain ⟨hA, hB, hC, -⟩ := h2 (Ioo_subset_Ico_self ht)
    have hle := h1 ht
    have hL : rhoAl θ K t ≤ lawAbs (armG θ K t) := hle.trans (max_le hA (lawAbs_nonneg _))
    refine ⟨hL, fun hF => hle.trans (max_le (hB hF) (le_max_right _ _)),
      fun hF => hle.trans (max_le (hC hF) (lawPlus_nonneg _)), fun hF0 => ⟨h3 ht hF0, ?_⟩⟩
    exact le_neg_third_of_le_lawAbs (by rw [← h3 ht hF0]; exact hL)
  · filter_upwards [hρb, hlawb, hzG] with t h1 h2 h3 ht
    obtain ⟨hA, hB, hC, -⟩ := h2 (Ioo_subset_Ioc_self ht)
    have hle := h1 ht
    have hL : rhoBe K t ≤ lawAbs (armF θ K t) := hle.trans (max_le hA (lawAbs_nonneg _))
    refine ⟨hL, fun hG => hle.trans (max_le (hB hG) (le_max_right _ _)),
      fun hG => hle.trans (max_le (hC hG) (lawPlus_nonneg _)), fun hG0 => ⟨h3 ht hG0, ?_⟩⟩
    exact le_neg_third_of_le_lawAbs (by rw [← h3 ht hG0]; exact hL)
  · filter_upwards [hρa, hρb, hlawa, hlawb] with t ha hb hla hlb ht hq
    have e1 := (hla (Ioo_subset_Ico_self ht)).2.2.2 hq
    have e2 := (hlb (Ioo_subset_Ioc_self ht)).2.2.2 hq
    have f1 := ha ht
    have f2 := hb ht
    rw [e1, max_self] at f1
    rw [e2, max_self] at f2
    exact ⟨le_antisymm f1 (rhoAl_nonneg _ _ _), le_antisymm f2 (rhoBe_nonneg _ _)⟩

/-! ## Part (b) -/

/-- No atom at a normal where `σ_K` is absolutely continuous. -/
theorem edgeLength_eq_zero_of_ac (hKc : IsCompact K) (hne : K.Nonempty) {T : Set ℝ} {ψ : ℝ}
    (hac : (sigmaK K).restrict T ≪ volume) (hψ : ψ ∈ T) : edgeLength K ψ = 0 := by
  have h0 := hac (measure_singleton ψ)
  rw [Measure.restrict_apply (measurableSet_singleton ψ), inter_eq_left.2 (singleton_subset_iff.2 hψ),
    sigmaK_singleton hKc hne, ENNReal.ofReal_eq_zero] at h0
  exact le_antisymm h0 (edgeLength_nonneg hKc hne ψ)

/-- On an edge of length zero, `e⁻_K = p · v = e⁺_K` for the vertex `p`. -/
theorem edgeMin_eq_of_mem (hKc : IsCompact K) {p : ℝ²} {ψ : ℝ} (hp : p ∈ edge K ψ)
    (h0 : edgeLength K ψ = 0) : edgeMin K ψ = ⟪p, v ψ⟫ ∧ edgeMax K ψ = ⟪p, v ψ⟫ := by
  have h1 := edgeMin_le_inner_v hKc hp
  have h2 := inner_v_le_edgeMax hKc hp
  rw [edgeLength] at h0
  constructor <;> linarith

/-- **Theorem 20.4.2(b)**. -/
theorem thm2042b : Thm2042b := by
  intro θ h1 hθc K hK hg hexp hnull
  have h2 : θ < π := hθc.trans_lt (θc_lt_θq.trans θq_lt_pi)
  have hθ : 0 < θ := by linarith [pi_pos]
  have hs := sin_ne_zero_of_obtuse h1 h2
  have hc := one_add_cos_ne_zero_of_obtuse h1 h2
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hcv := hK.convex
  have hsub : GammaO θ K ⊆ GammaK θ K := normPre_mono (union_subset_union
    (image_mono Ioo_subset_Ico_self) (image_mono Ioo_subset_Ioc_self))
  have hA := thm2042a θ h1 hθc K hK hg hexp
    (measure_mono_null (inter_subset_inter_left _ hsub) hnull)
  obtain ⟨ρa, hma, hba, hlea, -⟩ := hexp.alpha
  obtain ⟨ρb, hmb, hbb, hleb, -⟩ := hexp.beta
  have hLa : ∀ n : ℕ, LengthLe K (al θ 0) (al θ (θ - θ / (n + 2)))
      (fun ψ => ρa (ψ - (π / 2 - θ))) := by
    intro n
    have hV : al θ '' Icc 0 (θ - θ / (n + 2)) ⊆ al θ '' Ico 0 θ ∪ be '' Ioc 0 θ := by
      rintro ψ ⟨t, ht, rfl⟩
      exact Or.inl ⟨t, ⟨ht.1, ht.2.trans_lt (cover_lt hθ n)⟩, rfl⟩
    exact lengthLe_al hma hba hlea le_rfl (cover_lt hθ n)
      (measure_mono_null (inter_subset_inter_left _ (normPre_mono hV)) hnull)
  have hLb : ∀ n : ℕ, LengthLe K (be (θ / (n + 2))) (be θ) (fun ψ => ρb (ψ - π / 2)) := by
    intro n
    have hV : be '' Icc (θ / (n + 2)) θ ⊆ al θ '' Ico 0 θ ∪ be '' Ioc 0 θ := by
      rintro ψ ⟨t, ht, rfl⟩
      exact Or.inr ⟨t, ⟨(cover_pos hθ n).trans_le ht.1, ht.2⟩, rfl⟩
    exact lengthLe_be hmb hbb hleb (cover_pos hθ n) le_rfl
      (measure_mono_null (inter_subset_inter_left _ (normPre_mono hV)) hnull)
  -- no atoms on `J ∖ {π/2}`
  have hac : (sigmaK K).restrict (Jθ θ \ {π / 2}) ≪ volume := by
    have hsplit : Jθ θ \ {π / 2} ⊆
        (⋃ n : ℕ, Icc (al θ 0) (al θ (θ - θ / (n + 2)))) ∪
          ⋃ n : ℕ, Icc (be (θ / (n + 2))) (be θ) := by
      rintro ψ ⟨⟨hψ1, hψ2⟩, hψ3⟩
      rw [mem_singleton_iff] at hψ3
      rcases lt_or_gt_of_ne hψ3 with hlt | hgt
      · obtain ⟨n, -, hn⟩ := exists_mem_Ioo_cover (θ := θ) (t := (ψ - (π / 2 - θ) + θ) / 2)
          ⟨by linarith [hψ1], by linarith⟩
        have : ψ - (π / 2 - θ) ≥ 0 := by linarith
        refine Or.inl (mem_iUnion.2 ⟨n, ?_⟩)
        simp only [al, mem_Icc]; constructor <;> linarith
      · obtain ⟨n, hn, -⟩ := exists_mem_Ioo_cover (θ := θ) (t := (ψ - π / 2) / 2)
          ⟨by linarith, by linarith [hψ2]⟩
        refine Or.inr (mem_iUnion.2 ⟨n, ?_⟩)
        simp only [be, mem_Icc]; constructor <;> linarith
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have hU := ac_union (K := K)
      (ac_of_subset_iUnion (S := ⋃ n : ℕ, Icc (al θ 0) (al θ (θ - θ / (n + 2)))) subset_rfl
        fun n => ac_Icc_of_length_le hKc hne hcv
          (by simp only [al]; linarith [cover_lt hθ n, cover_le hθ n, cover_pos hθ n]) (hLa n))
      (ac_of_subset_iUnion (S := ⋃ n : ℕ, Icc (be (θ / (n + 2))) (be θ)) subset_rfl
        fun n => ac_Icc_of_length_le hKc hne hcv
          (by simp only [be]; linarith [cover_lt hθ n, cover_le hθ n]) (hLb n))
    have := hU h0
    rw [Measure.restrict_apply hA] at this ⊢
    exact measure_mono_null (inter_subset_inter_right _ hsplit) this
  -- the end values
  obtain ⟨-, hVR, hVL, -, -⟩ := lem2051 θ h1 h2 K hK hg
  have hα0 : al θ 0 ∈ Jθ θ \ {π / 2} := ⟨al_mem_Jθ ⟨le_rfl, hθ.le⟩, by
    simp only [al, mem_singleton_iff]; linarith⟩
  have hβθ : be θ ∈ Jθ θ \ {π / 2} := ⟨be_mem_Jθ ⟨hθ.le, le_rfl⟩, by
    simp only [be, mem_singleton_iff]; linarith⟩
  have hVRe := edgeMin_eq_of_mem hKc hVR (edgeLength_eq_zero_of_ac hKc hne hac hα0)
  have hVLe := edgeMin_eq_of_mem hKc hVL (edgeLength_eq_zero_of_ac hKc hne hac hβθ)
  have hbe0 : be 0 = π / 2 := by simp [be]
  have halθ : al θ θ = π / 2 := by simp [al]
  have htop := hK.supp_top
  have hF0 : armF θ K 0 = cos θ / sin θ ^ 2 := by
    have hd : ⟪innerC θ K 0 - VR K, v (al θ 0)⟫ = cos θ / sin θ := by
      rw [inner_v_al_eq hs, inner_sub_left, inner_sub_left, inner_innerC_u_al hs hc,
        inner_innerC_u_be hs hc, hVR.2, hbe0, htop, inner_u_pi_div_two]
      simp only [VR, vec_coord_one]
      ring
    rw [armF, hVRe.1, ← inner_sub_left, hd]
    field_simp
  have hGθ : armG θ K θ = cos θ / sin θ ^ 2 := by
    have hd : ⟪VL K - innerC θ K θ, v (be θ)⟫ = cos θ / sin θ := by
      rw [inner_v_be_eq hs, inner_sub_left, inner_sub_left, inner_innerC_u_al hs hc,
        inner_innerC_u_be hs hc, hVL.2, halθ, htop, inner_u_pi_div_two]
      simp only [VL, vec_coord_one]
      ring
    rw [armG, hVLe.2, ← inner_sub_left, hd]
    field_simp
  -- the refined law and (20.6) on `[0, θ]`
  have hend : ∀ᵐ t : ℝ, t ∈ Icc 0 θ → t ∈ Ioo 0 θ := by
    filter_upwards [(countable_singleton (0 : ℝ)).ae_notMem volume,
      (countable_singleton θ).ae_notMem volume] with t h0 hθ' ht
    rw [mem_singleton_iff] at h0 hθ'
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 hθ'⟩
  refine ⟨⟨hK, hg, hac⟩, ⟨?_, ?_⟩, ?_, hF0, hGθ⟩
  · filter_upwards [hA.law.1, hend] with t h h' ht using h (h' ht)
  · filter_upwards [hA.law.2, hend] with t h h' ht using h (h' ht)
  · filter_upwards [hA.eq206, hend] with t h h' ht using h (h' ht)

end AngledSofa.Obtuse.PatternI.C2076
