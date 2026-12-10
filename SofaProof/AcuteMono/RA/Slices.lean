import SofaProof.FiveSofa.Slices
import SofaProof.AcuteMono.RA.Connected

/-!
# Slices of the five-phase cap and of its niche

* **Horizontal slices of the cap**: at height `y ∈ [0, 1)` the cap is the interval
  `[M - R(y), R(y)]`, where `R(y) = c_α(σ(y))₁` and `σ` inverts the height of the contact point
  `c_α` on `[φ, θ]` (`inCap_iff_of_lt_one`).  On phase I the contact point does not move.
* **Vertical slices of the niche** (Proposition 10.6.6 (iii), Theorem 10.4.1 (S3)): the niche
  `K \ G` is the region between the floor and the niche boundary `Σ`, over the open interval
  `(E_D(0)₁, E_B(θ)₁)` (`mem_niche_iff`).
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

namespace RA

open Real Set MeasureTheory Filter Topology FivePhase

/-- **Change of variables** `y = f(u)` for an injective `f` on `[a, b]` that is differentiable off
a countable set, applied to a function of the inverse `u = f⁻¹(y)`. -/
theorem integral_image_invFunOn_off {f f' g : ℝ → ℝ} {a b : ℝ} {S : Set ℝ} (hS : S.Countable)
    (hf : ∀ x ∉ S, HasDerivAt f (f' x) x) (hinj : InjOn f (Icc a b))
    (hi : IntegrableOn (fun u => |f' u| * g u) (Icc a b)) :
    IntegrableOn (fun y => g (Function.invFunOn f (Icc a b) y)) (f '' Icc a b) ∧
      ∫ y in f '' Icc a b, g (Function.invFunOn f (Icc a b) y) =
        ∫ u in Icc a b, |f' u| * g u := by
  set s := Icc a b \ S
  have hs : MeasurableSet s := measurableSet_Icc.diff hS.measurableSet
  have hd : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x := fun x hx => (hf x hx.2).hasDerivWithinAt
  have hinj' : InjOn f s := hinj.mono sdiff_subset
  have hae1 : f '' s =ᵐ[volume] f '' Icc a b := by
    rw [ae_eq_set]
    refine ⟨by rw [sdiff_eq_empty.mpr (image_mono sdiff_subset), measure_empty], ?_⟩
    refine measure_mono_null (t := f '' S) ?_ ((hS.image f).measure_zero volume)
    rintro _ ⟨⟨u, hu, rfl⟩, hn⟩
    by_cases huS : u ∈ S
    · exact ⟨u, huS, rfl⟩
    · exact absurd ⟨u, ⟨hu, huS⟩, rfl⟩ hn
  have hae2 : s =ᵐ[volume] Icc a b := by
    rw [ae_eq_set]
    refine ⟨by rw [sdiff_eq_empty.mpr sdiff_subset, measure_empty], ?_⟩
    refine measure_mono_null (t := S) ?_ (hS.measure_zero volume)
    intro u hu
    by_contra huS
    exact hu.2 ⟨hu.1, huS⟩
  have hcongr : EqOn (fun u => |f' u| • g (Function.invFunOn f (Icc a b) (f u)))
      (fun u => |f' u| * g u) s := by
    intro u hu
    simp only [smul_eq_mul, hinj.leftInvOn_invFunOn hu.1]
  constructor
  · refine IntegrableOn.congr_set_ae ?_ hae1.symm
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd hinj']
    exact (hi.mono_set sdiff_subset).congr_fun hcongr.symm hs
  · rw [← setIntegral_congr_set hae1, integral_image_eq_integral_abs_deriv_smul hs hd hinj',
      setIntegral_congr_fun hs hcongr, setIntegral_congr_set hae2]

/-- The reflection preserves the cap. -/
theorem inCap_mirror {θ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) {x y : ℝ} (h : InCap θ f x y) :
    InCap θ f (Mid θ f - x) y := by
  obtain ⟨h0, h1, h⟩ := h
  refine ⟨h0, h1, fun t ht => ?_⟩
  have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  constructor
  · rw [aval_eq_bval hf, sub_sub_cancel]; exact (h _ ht').2
  · rw [bval_eq_aval hf, sub_sub_cancel]; exact (h _ ht').1

namespace Setup

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

-- The `Setup` argument is kept on every lemma so that dot notation `S.foo` works.
set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

/-! ### The contact point `c_α` -/

theorem rhoA_of_I {t : ℝ} (h : t ≤ φ) : rhoA θ φ ψ lam t = 0 := by rw [rhoA, if_pos h]

theorem rhoA_pos {t : ℝ} (h₁ : φ < t) (h₂ : t ≤ θ) : 0 < rhoA θ φ ψ lam t := by
  have := S.Ga_nonneg ⟨by linarith [S.φpos], h₂⟩
  unfold rhoA
  rw [if_neg (not_le.mpr h₁)]
  split_ifs with hA hB
  · exact S.Ga_pos ⟨by linarith [S.φpos], h₂⟩ (by linarith [S.ψθ, S.φψ, S.φpos])
  · linarith
  · norm_num

theorem not_mem_breaks_of_I {t : ℝ} (h : t < φ) : t ∉ breaks θ φ ψ := by
  simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨h.ne, (by linarith [S.φ_lt_θψ] : t < θ - ψ).ne, (by linarith [S.φ_lt_θφ] : t < θ - φ).ne⟩

theorem Ca2_zero : Ca2 θ 𝔣 0 = 0 := by
  have hs := S.hs
  rw [Ca2, Y2_zero, S.arm_zero, sub_zero]; field_simp; ring

/-- On phase I the contact point `c_α` does not move. -/
theorem Ca_const {t : ℝ} (ht : t ∈ Icc 0 φ) :
    Ca1 θ 𝔣 t = Ca1 θ 𝔣 0 ∧ Ca2 θ 𝔣 t = Ca2 θ 𝔣 0 := by
  have hzero : ∀ {k : ℝ → ℝ} {k' : ℝ → ℝ}, Continuous k → (∀ x ∈ Ioo 0 φ, HasDerivAt k (k' x) x) →
      (∀ x ∈ Ioo 0 φ, k' x = 0) → k t = k 0 := fun hk hd h0 => by
    have h1 := monotoneOn_Icc_of_deriv hk.continuousOn hd fun x hx => (h0 x hx).symm.le
    have h2 := antitoneOn_Icc_of_deriv hk.continuousOn hd fun x hx => (h0 x hx).le
    exact le_antisymm (h2 ⟨le_rfl, S.φpos.le⟩ ht ht.1) (h1 ⟨le_rfl, S.φpos.le⟩ ht ht.1)
  exact ⟨hzero (continuous_Ca1 S.hf) (fun x hx => S.hasDerivAt_Ca1 (S.not_mem_breaks_of_I hx.2))
      fun x hx => by rw [S.rhoA_of_I hx.2.le]; ring,
    hzero (continuous_Ca2 S.hf) (fun x hx => S.hasDerivAt_Ca2 (S.not_mem_breaks_of_I hx.2))
      fun x hx => by rw [S.rhoA_of_I hx.2.le]; ring⟩

theorem Ca2_phi : Ca2 θ 𝔣 φ = 0 := by
  rw [(S.Ca_const ⟨S.φpos.le, le_rfl⟩).2, S.Ca2_zero]

theorem Ioo_not_mem_breaks {a b t : ℝ} (ht : t ∈ Ioo a b)
    (h : ∀ c ∈ breaks θ φ ψ, c ∉ Ioo a b) : t ∉ breaks θ φ ψ := fun hb => h t hb ht

/-- The height of `c_α` increases strictly on `[φ, θ]`. -/
theorem Ca2_strictMonoOn : StrictMonoOn (Ca2 θ 𝔣) (Icc φ θ) := by
  have hpiece : ∀ a b, φ ≤ a → b ≤ θ → (∀ c ∈ breaks θ φ ψ, c ∉ Ioo a b) →
      StrictMonoOn (Ca2 θ 𝔣) (Icc a b) := fun a b ha hb hbr =>
    strictMonoOn_Icc_of_deriv (continuous_Ca2 S.hf).continuousOn (fun x hx => S.hasDerivAt_Ca2 (S.Ioo_not_mem_breaks hx hbr))
      fun x hx => mul_pos (S.rhoA_pos (by linarith [hx.1]) (by linarith [hx.2]))
        (sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1, S.φpos, pi_pos, S.h1]))
  have hbr : ∀ a b : ℝ, (φ ≤ a ∨ b ≤ φ) → (θ - ψ ≤ a ∨ b ≤ θ - ψ) → (θ - φ ≤ a ∨ b ≤ θ - φ) →
      ∀ c ∈ breaks θ φ ψ, c ∉ Ioo a b := by
    intro a b h1 h2 h3 c hc hcab
    simp only [breaks, mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl
    · rcases h1 with h | h <;> linarith [hcab.1, hcab.2]
    · rcases h2 with h | h <;> linarith [hcab.1, hcab.2]
    · rcases h3 with h | h <;> linarith [hcab.1, hcab.2]
  have h1 := hpiece φ (θ - ψ) le_rfl S.θψ_le
    (hbr _ _ (Or.inl le_rfl) (Or.inr le_rfl) (Or.inr S.θψ_lt_θφ.le))
  have h2 := hpiece (θ - ψ) (θ - φ) S.φ_lt_θψ.le (by linarith [S.φpos])
    (hbr _ _ (Or.inl S.φ_lt_θψ.le) (Or.inl le_rfl) (Or.inr le_rfl))
  have h3 := hpiece (θ - φ) θ S.φ_lt_θφ.le le_rfl
    (hbr _ _ (Or.inl S.φ_lt_θφ.le) (Or.inl S.θψ_lt_θφ.le) (Or.inl le_rfl))
  exact StrictMonoOn.Icc_glue (StrictMonoOn.Icc_glue h1 h2 S.φ_lt_θψ.le S.θψ_lt_θφ.le) h3
    (by linarith [S.φ_lt_θψ, S.θψ_lt_θφ]) (by linarith [S.φpos])

theorem Ca2_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ θ) : Ca2 θ 𝔣 a ≤ Ca2 θ 𝔣 b :=
  le_of_deriv_off (breaks_countable θ φ ψ) (continuous_Ca2 S.hf)
    (fun x hx => S.hasDerivAt_Ca2 hx) hab
    (S.intervalIntegrable_rhoA_mul (k := fun x => sin (θ - x)) (by fun_prop) a b) fun x hx =>
      mul_nonneg (S.rhoA_nonneg ⟨ha.trans hx.1, hx.2.trans hb⟩)
        (sin_sub_nonneg_of_mem S.h0 S.h1 ⟨ha.trans hx.1, hx.2.trans hb⟩)

theorem Ca1_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ θ) : Ca1 θ 𝔣 b ≤ Ca1 θ 𝔣 a := by
  have := le_of_deriv_off (h := fun x => -Ca1 θ 𝔣 x) (breaks_countable θ φ ψ)
    (continuous_Ca1 S.hf).neg (fun x hx => (S.hasDerivAt_Ca1 hx).neg) hab
    ((S.intervalIntegrable_rhoA_mul (k := fun x => cos (θ - x)) (by fun_prop) a b).neg.neg)
    fun x hx => by
      simp only [neg_neg]
      exact mul_nonneg (S.rhoA_nonneg ⟨ha.trans hx.1, hx.2.trans hb⟩)
        (cos_sub_nonneg_of_mem S.h0 S.h1 ⟨ha.trans hx.1, hx.2.trans hb⟩)
  linarith

/-- Every contact point `c_α(x)` lies in the cap. -/
theorem inCap_Ca {x : ℝ} (hx : x ∈ Icc 0 θ) : InCap θ 𝔣 (Ca1 θ 𝔣 x) (Ca2 θ 𝔣 x) := by
  have hθπ : θ < π := by linarith [S.h1, pi_pos]
  have ha : ∀ t ∈ Icc 0 θ, aval θ 𝔣 t (Ca1 θ 𝔣 x) (Ca2 θ 𝔣 x) ≤ 0 := fun t ht => by
    rcases le_total t x with htx | hxt
    · have := S.avalCa_le t htx fun r hr => mul_nonpos_of_nonneg_of_nonpos
        (S.rhoA_nonneg ⟨ht.1.trans hr.1, hr.2.trans hx.2⟩)
        (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hr.1]) (by linarith [hr.2, hx.2, ht.1]))
      rwa [aval_Ca_self] at this
    · have := le_of_deriv_off (h := fun x => aval θ 𝔣 t (Ca1 θ 𝔣 x) (Ca2 θ 𝔣 x))
        (breaks_countable θ φ ψ) (S.continuous_avalCa t) (fun x hx => S.hasDerivAt_avalCa t hx)
        hxt (S.intervalIntegrable_rhoA_mul (k := fun x => sin (t - x)) (by fun_prop) x t)
        fun r hr => mul_nonneg (S.rhoA_nonneg ⟨hx.1.trans hr.1, hr.2.trans ht.2⟩)
          (sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.2]) (by linarith [hr.1, hx.1, ht.2]))
      simp only [aval_Ca_self] at this
      exact this
  have hw : Mid θ 𝔣 - Ca1 θ 𝔣 x ≤ Ca1 θ 𝔣 x := by
    have := S.Ca1_le hx.1 hx.2 le_rfl
    have := S.Cb1_le_Ca1
    rw [S.Cb1_zero_eq] at this
    linarith
  refine ⟨?_, ?_, fun t ht => ⟨ha t ht, ?_⟩⟩
  · rw [← S.Ca2_zero]; exact S.Ca2_le le_rfl hx.1 hx.2
  · rw [← S.Ca2_self]; exact S.Ca2_le hx.1 hx.2 le_rfl
  · have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [bval_eq_aval S.hf]
    exact (aval_le_aval S.h0 S.h1 ht' hw le_rfl).trans (ha _ ht')

theorem image_Ca2 : Ca2 θ 𝔣 '' Icc φ θ = Icc 0 1 := by
  refine Subset.antisymm ?_ ?_
  · have := S.Ca2_strictMonoOn.monotoneOn.image_Icc_subset
    rwa [S.Ca2_phi, S.Ca2_self] at this
  · have := intermediate_value_Icc S.φθ (continuous_Ca2 (θ := θ) S.hf).continuousOn
    rwa [S.Ca2_phi, S.Ca2_self] at this

/-- The inverse of the height of `c_α` on `[φ, θ]`. -/
def σa (θ φ ψ lam : ℝ) : ℝ → ℝ := Function.invFunOn (Ca2 θ (fivePhaseArm θ φ ψ lam)) (Icc φ θ)

/-- The right end of the horizontal slice of the cap at height `y`. -/
def Rk (θ φ ψ lam y : ℝ) : ℝ := Ca1 θ (fivePhaseArm θ φ ψ lam) (σa θ φ ψ lam y)

theorem σa_spec {y : ℝ} (hy : y ∈ Icc 0 1) :
    σa θ φ ψ lam y ∈ Icc φ θ ∧ Ca2 θ 𝔣 (σa θ φ ψ lam y) = y := by
  rw [← S.image_Ca2] at hy
  exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩

/-- **The horizontal slices of the cap.** -/
theorem inCap_iff_of_lt_one {x y : ℝ} (hy : y ∈ Ico 0 1) :
    InCap θ 𝔣 x y ↔ x ∈ Icc (Mid θ 𝔣 - Rk θ φ ψ lam y) (Rk θ φ ψ lam y) := by
  obtain ⟨ha, ea⟩ := S.σa_spec (Ico_subset_Icc_self hy)
  set ta := σa θ φ ψ lam y
  have hta : ta < θ := by
    rcases eq_or_lt_of_le ha.2 with e | e
    · rw [e, S.Ca2_self] at ea; linarith [hy.2]
    · exact e
  have ha' : ta ∈ Icc 0 θ := ⟨S.φpos.le.trans ha.1, ha.2⟩
  have hsin : 0 < sin (θ - ta) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ha'.1, S.h1, pi_pos])
  have hright : ∀ x, InCap θ 𝔣 x y → x ≤ Rk θ φ ψ lam y := fun x hx => by
    have h2 := (hx.2.2 ta ha').1
    have e := aval_sub θ 𝔣 ta x y (Ca1 θ 𝔣 ta) (Ca2 θ 𝔣 ta)
    rw [aval_Ca_self, ea, sub_self, zero_mul, add_zero] at e
    by_contra hlt
    have : 0 < (x - Ca1 θ 𝔣 ta) * sin (θ - ta) :=
      mul_pos (by simp only [Rk] at hlt; linarith) hsin
    linarith
  have hA := S.inCap_Ca ha'
  rw [ea] at hA
  have hw : Mid θ 𝔣 - Ca1 θ 𝔣 ta ≤ Ca1 θ 𝔣 ta := by
    have := S.Ca1_le ha'.1 ha'.2 le_rfl
    have := S.Cb1_le_Ca1
    rw [S.Cb1_zero_eq] at this
    linarith
  constructor
  · intro hx
    refine ⟨?_, hright x hx⟩
    have := hright _ (inCap_mirror S.hf hx)
    linarith
  · rintro ⟨hl, hr⟩
    have hB := inCap_mirror S.hf hA
    simp only [Rk] at hl hr
    rcases eq_or_lt_of_le hw with e | e
    · rw [show x = Ca1 θ 𝔣 ta by linarith]; exact hA
    · set D := Ca1 θ 𝔣 ta - (Mid θ 𝔣 - Ca1 θ 𝔣 ta)
      have hd : 0 < D := by simp only [D]; linarith
      have := inCap_combo (a := (Ca1 θ 𝔣 ta - x) / D) (b := (x - (Mid θ 𝔣 - Ca1 θ 𝔣 ta)) / D)
        (div_nonneg (by linarith) hd.le) (div_nonneg (by linarith) hd.le) (by field_simp; ring)
        hB hA
      convert this using 1
      · field_simp; ring
      · field_simp; ring

theorem integral_Rk :
    IntegrableOn (Rk θ φ ψ lam) (Icc 0 1) ∧
      ∫ y in Icc 0 1, Rk θ φ ψ lam y =
        ∫ u in Icc φ θ, |rhoA θ φ ψ lam u * sin (θ - u)| * Ca1 θ 𝔣 u := by
  rw [← S.image_Ca2]
  refine integral_image_invFunOn_off (breaks_countable θ φ ψ) (fun x hx => S.hasDerivAt_Ca2 hx)
    S.Ca2_strictMonoOn.injOn ?_
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le S.φθ).mp
    (S.intervalIntegrable_rhoA_mul (k := fun x => sin (θ - x)) (by fun_prop) φ θ)
  exact (show IntegrableOn (fun u => |rhoA θ φ ψ lam u * sin (θ - u)|) (Icc φ θ) volume from
    hi.abs).mul_continuousOn (continuous_Ca1 S.hf).continuousOn isCompact_Icc

end Setup

end RA

end FiveSofa

end AngledSofa
