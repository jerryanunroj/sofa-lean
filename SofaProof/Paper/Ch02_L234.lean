import Sofa.SurfaceThm
import Sofa.CapHalf

/-!
# Lemma 2.3.4 (Gaps between supporting directions), as printed

**Lemma 2.3.4** (Gaps between supporting directions). Let `E ⊂ S¹` be nonempty and closed,
with each complementary arc shorter than `π`. For a convex body `K` the following are
equivalent:
`K = ⋂_{ψ ∈ E} H_K(ψ)`, `σ_K(S¹ ∖ E) = 0`, `v^+_K(a) = v^-_K(b)` for every gap `(a, b)`.
The common vertex supports every direction in the gap.

## Formalization

Directions are real angles. A closed set `E ⊂ S¹` is a closed `2π`-periodic set `E ⊆ ℝ`
(`x ∈ E ↔ x + 2π ∈ E`). A gap is an open interval `(a, b)` with `a < b`, `a, b ∈ E` and no point
of `E` inside (`IsGap E a b`); these are the lifts of the complementary arcs. The surface area
measure is sofa-formal's `Sofa.sigmaK`, the periodic lift of `σ_K` to `ℝ` (see `Ch02_P232.lean`),
and `σ_K(S¹ ∖ E) = 0` reads `sigmaK K Eᶜ = 0`. `H_K(ψ)` is `hpLe ψ (supportFn K ψ)`.

## Proof (as printed)

Let `P = v^+_K(a)`, `Q = v^-_K(b)` and `V = ℓ_K(a) ∩ ℓ_K(b)` (`Sofa.vtx2 K a b`). The support
inequalities give `V − P = λ v_a` and `Q − V = μ v_b` with `λ, μ ≥ 0`. If `V · u_ψ` exceeded both
`P · u_ψ` and `Q · u_ψ`, then `sin(ψ − a) > 0` and `sin(ψ − b) < 0`; since `b − a < π`, this
happens only inside the gap. So `V` satisfies every support inequality indexed by `E`; if they
cut out `K`, then `V ∈ K`, forcing `P = V = Q` (`lem234_vertex_eq_of_iInter`).

Conversely, if `P = Q`, then `σ_K((a, b)) = 0` (below), so `v^+_K` is constant on `[a, b)` and
the common vertex supports every normal in the gap (`lem234_supportFn_gap`). Every such normal
is a nonnegative combination of the two end normals, so the missing inequalities follow from
the two end inequalities (`lem234_iInter_of_vertex_eq`, using that a convex body is the
intersection of all its supporting half-planes, `Sofa.mem_of_forall_inner_le_supportFn`).

Finally, Proposition 2.3.2 and Lemma 2.2.1 give `Q − P = ∫_{(a,b)} v_ψ dσ_K`. Its scalar
product with `v_{(a+b)/2}` has strictly positive integrand, so it vanishes precisely when the
gap has zero mass (`lem234_sigma_gap_eq_zero`, `lem234_vertex_eq_of_sigma`). The complement of
`E` is covered by the gaps, so `σ_K(Eᶜ) = 0` iff every gap has zero mass
(`lem234_exists_gap`, `Mathlib`'s `measure_null_of_locally_null`).

## Main statements

* `IsGap E a b`; `lem234_exists_gap`: every point outside `E` lies in a gap.
* `lem234_vertex_eq_of_sigma`, `lem234_sigma_gap_eq_zero`: `v^+_K(a) = v^-_K(b)` iff
  `σ_K((a, b)) = 0` (for `0 < b − a < π`).
* `lem234_supportFn_gap`: the common vertex supports every direction in the gap.
* `lem234`: the three conditions are equivalent.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa
open scoped RealInnerProductSpace EuclideanGeometry ENNReal

/-- `(a, b)` is a gap of `E ⊆ ℝ`: `a < b`, `a, b ∈ E`, and no point of `E` lies in `(a, b)`. -/
def IsGap (E : Set ℝ) (a b : ℝ) : Prop := a < b ∧ a ∈ E ∧ b ∈ E ∧ ∀ x ∈ Ioo a b, x ∉ E

/-! ## Periodic sets and their gaps -/

theorem lem234_mem_shift {E : Set ℝ} (hper : ∀ x, x + 2 * π ∈ E ↔ x ∈ E) (k : ℤ) (x : ℝ) :
    x + k * (2 * π) ∈ E ↔ x ∈ E := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show x + ((i : ℤ) + 1 : ℤ) * (2 * π) = (x + (i : ℤ) * (2 * π)) + 2 * π by push_cast; ring,
      hper, ih]
  | pred i ih =>
    have e : x + ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π = x + ((-(i : ℤ) : ℤ) : ℝ) * (2 * π) := by
      push_cast; ring
    rw [← hper, e, ih]

/-- Every point outside a closed nonempty `2π`-periodic set lies in a gap. -/
theorem lem234_exists_gap {E : Set ℝ} (hE : IsClosed E) (hne : E.Nonempty)
    (hper : ∀ x, x + 2 * π ∈ E ↔ x ∈ E) {x : ℝ} (hx : x ∉ E) :
    ∃ a b, IsGap E a b ∧ x ∈ Ioo a b := by
  obtain ⟨e, he⟩ := hne
  have hpi := two_pi_pos
  obtain ⟨n, hn⟩ := exists_nat_ge (|e - x| / (2 * π))
  have hn' : |e - x| ≤ n * (2 * π) := by rwa [div_le_iff₀ hpi] at hn
  have hlo : e + ((-n : ℤ) : ℝ) * (2 * π) ∈ E ∩ Iic x := by
    refine ⟨(lem234_mem_shift hper _ e).2 he, ?_⟩
    push_cast
    have := le_abs_self (e - x)
    show _ ≤ x; linarith
  have hhi : e + ((n : ℤ) : ℝ) * (2 * π) ∈ E ∩ Ici x := by
    refine ⟨(lem234_mem_shift hper _ e).2 he, ?_⟩
    push_cast
    have := neg_abs_le (e - x)
    show x ≤ _; linarith
  have hbddA : BddAbove (E ∩ Iic x) := ⟨x, fun y hy => hy.2⟩
  have hbddB : BddBelow (E ∩ Ici x) := ⟨x, fun y hy => hy.2⟩
  have haE := (hE.inter isClosed_Iic).csSup_mem ⟨_, hlo⟩ hbddA
  have hbE := (hE.inter isClosed_Ici).csInf_mem ⟨_, hhi⟩ hbddB
  set a := sSup (E ∩ Iic x)
  set b := sInf (E ∩ Ici x)
  have hax : a < x := lt_of_le_of_ne haE.2 fun h => hx (h ▸ haE.1)
  have hxb : x < b := lt_of_le_of_ne hbE.2 fun h => hx (h.symm ▸ hbE.1)
  refine ⟨a, b, ⟨hax.trans hxb, haE.1, hbE.1, fun y hy hyE => ?_⟩, hax, hxb⟩
  rcases le_total y x with h | h
  · have := le_csSup hbddA ⟨hyE, h⟩; linarith [hy.1]
  · have := csInf_le hbddB ⟨hyE, h⟩; linarith [hy.2]

/-! ## A gap without mass -/

variable {K : Set ℝ²}

/-- If `σ_K((a, b)) = 0`, then `v^+_K` is constant on `[a, b)` and `v^-_K(b) = v^+_K(a)`. -/
theorem lem234_vertex_const (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ} (hab : a < b)
    (h0 : sigmaK K (Ioo a b) = 0) :
    (∀ x ∈ Ico a b, vtxP K x = vtxP K a) ∧ vtxM K b = vtxP K a := by
  have hc : ∀ x ∈ Ico a b, vtxP K x = vtxP K a := by
    intro x hx
    have h := vtxP_sub_eq_setIntegral hK hne hx.1
    have hz : sigmaK K (Ioc a x) = 0 :=
      measure_mono_null (fun y (hy : y ∈ Ioc a x) => (⟨hy.1, hy.2.trans_lt hx.2⟩ : y ∈ Ioo a b)) h0
    rw [setIntegral_measure_zero _ hz] at h
    exact sub_eq_zero.1 h
  refine ⟨hc, ?_⟩
  have h1 := tendsto_vtxP_left hK hne b
  have h2 : Tendsto (vtxP K) (𝓝[<] b) (𝓝 (vtxP K a)) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsLT hab] with y hy
    exact (hc y ⟨hy.1.le, hy.2⟩).symm
  exact tendsto_nhds_unique h1 h2

/-- **Lemma 2.3.4**, last sentence: if `σ_K((a, b)) = 0`, the common vertex `v^+_K(a) = v^-_K(b)`
supports every direction in `[a, b]`. -/
theorem lem234_supportFn_gap (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ} (hab : a < b)
    (h0 : sigmaK K (Ioo a b) = 0) {ψ : ℝ} (hψ : ψ ∈ Icc a b) :
    supportFn K ψ = ⟪vtxP K a, u ψ⟫ := by
  obtain ⟨hc, hM⟩ := lem234_vertex_const hK hne hab h0
  rcases eq_or_lt_of_le hψ.2 with h | h
  · rw [h, ← hM, inner_vtxM_u]
  · rw [← hc ψ ⟨hψ.1, h⟩, inner_vtxP_u]

/-- `cos ((b − a)/2) ≤ v_ψ · v_m` for `ψ ∈ (a, b)` and `m = (a + b)/2`, when `b − a < π`. -/
theorem lem234_cos_le {a b ψ : ℝ} (hab : b - a < π) (hψ : ψ ∈ Ioo a b) :
    cos ((b - a) / 2) ≤ ⟪v ψ, v ((a + b) / 2)⟫ := by
  rw [inner_v_v_eq_cos, ← cos_abs ((a + b) / 2 - ψ)]
  refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ?_
  rw [abs_le]; constructor <;> linarith [hψ.1, hψ.2]

/-- **Lemma 2.3.4**, the last step: if `0 < b − a < π` and `v^+_K(a) = v^-_K(b)`, then the gap
has zero mass. -/
theorem lem234_sigma_gap_eq_zero (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ} (hab : a < b)
    (hπ : b - a < π) (hPQ : vtxP K a = vtxM K b) : sigmaK K (Ioo a b) = 0 := by
  set m := (a + b) / 2
  set c := cos ((b - a) / 2) with hcdef
  have hc : 0 < c := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  -- the lower bound `c σ_K((a, x]) ≤ (v^+_K(x) − P) · v_m`
  have hbound : ∀ x ∈ Ioo a b,
      c * (arcFn K x - arcFn K a) ≤ ⟪vtxP K x - vtxP K a, v m⟫ := by
    intro x hx
    rw [vtxP_sub_eq_setIntegral hK hne hx.1.le, real_inner_comm,
      ← _root_.integral_inner (𝕜 := ℝ) (integrableOn_v K a x) (v m)]
    have hint : IntegrableOn (fun ψ => ⟪v m, v ψ⟫) (Ioc a x) (sigmaK K) :=
      (ContinuousOn.integrableOn_compact isCompact_Icc
        ((continuous_const.inner continuous_v).continuousOn)).mono_set Ioc_subset_Icc_self
    have hmono : ∫ ψ in Ioc a x, c ∂(sigmaK K) ≤ ∫ ψ in Ioc a x, ⟪v m, v ψ⟫ ∂(sigmaK K) := by
      refine setIntegral_mono_on (integrableOn_const_sigmaK K c a x) hint measurableSet_Ioc ?_
      intro ψ hψ
      rw [real_inner_comm]
      exact lem234_cos_le hπ ⟨hψ.1, hψ.2.trans_lt hx.2⟩
    rw [setIntegral_const, smul_eq_mul, Measure.real, sigmaK_Ioc_toReal hK hne hx.1.le] at hmono
    linarith
  -- pass to the limit `x ↑ b`
  have hlim : Tendsto (fun x => ⟪vtxP K x - vtxP K a, v m⟫) (𝓝[<] b) (𝓝 0) := by
    have hc' : Continuous fun z : ℝ² => ⟪z - vtxP K a, v m⟫ :=
      (continuous_id.sub continuous_const).inner continuous_const
    have := (hc'.tendsto (vtxM K b)).comp (tendsto_vtxP_left hK hne b)
    rwa [← hPQ, sub_self, inner_zero_left] at this
  have hzero : ∀ x₀ ∈ Ioo a b, sigmaK K (Ioc a x₀) = 0 := by
    intro x₀ hx₀
    have hle : c * (arcFn K x₀ - arcFn K a) ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hx₀.2] with x hx
      have h1 := hbound x ⟨hx₀.1.trans hx.1, hx.2⟩
      have h2 := arcFn_mono hK hne hx.1.le
      nlinarith
    have hnn := arcFn_mono hK hne hx₀.1.le
    have : arcFn K x₀ - arcFn K a = 0 := by nlinarith
    rw [sigmaK_Ioc hK hne, this, ENNReal.ofReal_zero]
  -- `(a, b)` is the union of the `(a, x_n]`
  have hcover : Ioo a b ⊆ ⋃ n : ℕ, Ioc a (b - (b - a) / (n + 2)) := by
    intro y hy
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (b - y))
    have hby : 0 < b - y := by linarith [hy.2]
    refine mem_iUnion.2 ⟨n, hy.1, ?_⟩
    have hn2 : (b - a) / (b - y) < n + 2 := by linarith
    rw [div_lt_iff₀ hby] at hn2
    have : (b - a) / (n + 2) < b - y := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  refine measure_mono_null hcover (measure_iUnion_null fun n => hzero _ ⟨?_, ?_⟩)
  · have : (b - a) / (n + 2) < b - a := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  · have : 0 < (b - a) / (n + 2) := by
      have : (0 : ℝ) < n + 2 := by positivity
      exact div_pos (by linarith) this
    linarith

/-- **Lemma 2.3.4**: for `0 < b − a < π`, `v^+_K(a) = v^-_K(b)` iff `σ_K((a, b)) = 0`. -/
theorem lem234_vertex_eq_iff_sigma (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ}
    (hab : a < b) (hπ : b - a < π) : vtxP K a = vtxM K b ↔ sigmaK K (Ioo a b) = 0 :=
  ⟨lem234_sigma_gap_eq_zero hK hne hab hπ,
    fun h => (lem234_vertex_const hK hne hab h).2.symm⟩

/-! ## The intersection condition -/

/-- `u_ψ = (sin (b − ψ) u_a + sin (ψ − a) u_b) / sin (b − a)`, written without division. -/
theorem lem234_u_comb (a b ψ : ℝ) :
    sin (b - a) • u ψ = sin (b - ψ) • u a + sin (ψ - a) • u b := by
  ext i
  fin_cases i <;> simp [u, sin_sub] <;> ring

/-- If the vertex at both ends of `[a, b]` is the same point `P` (with `0 < b − a < π`), the two
end inequalities imply every inequality `p · u_ψ ≤ h_K(ψ)`, `ψ ∈ [a, b]`. -/
theorem lem234_inner_le_of_ends (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ} (hab : a < b)
    (hπ : b - a < π) (h0 : sigmaK K (Ioo a b) = 0) {p : ℝ²}
    (ha : ⟪p, u a⟫ ≤ supportFn K a) (hb : ⟪p, u b⟫ ≤ supportFn K b) {ψ : ℝ}
    (hψ : ψ ∈ Icc a b) : ⟪p, u ψ⟫ ≤ supportFn K ψ := by
  have hs : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) hπ
  have hs1 : 0 ≤ sin (b - ψ) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ.2]) (by linarith [hψ.1])
  have hs2 : 0 ≤ sin (ψ - a) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ.1]) (by linarith [hψ.2])
  have hP := lem234_supportFn_gap hK hne hab h0 hψ
  have hPa := lem234_supportFn_gap hK hne hab h0 (left_mem_Icc.2 hab.le)
  have hPb := lem234_supportFn_gap hK hne hab h0 (right_mem_Icc.2 hab.le)
  have hcomb := lem234_u_comb a b ψ
  have e1 : sin (b - a) * ⟪p, u ψ⟫ =
      sin (b - ψ) * ⟪p, u a⟫ + sin (ψ - a) * ⟪p, u b⟫ := by
    rw [← real_inner_smul_right, hcomb, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
  have e2 : sin (b - a) * supportFn K ψ =
      sin (b - ψ) * supportFn K a + sin (ψ - a) * supportFn K b := by
    rw [hP, hPa, hPb, ← real_inner_smul_right, hcomb, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
  have : sin (b - a) * ⟪p, u ψ⟫ ≤ sin (b - a) * supportFn K ψ := by
    rw [e1, e2]
    exact add_le_add (mul_le_mul_of_nonneg_left ha hs1) (mul_le_mul_of_nonneg_left hb hs2)
  exact le_of_mul_le_mul_left this hs

/-- **Lemma 2.3.4**, (3) ⟹ (1). -/
theorem lem234_iInter_of_vertex_eq (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {E : Set ℝ} (hE : IsClosed E) (hEne : E.Nonempty) (hper : ∀ x, x + 2 * π ∈ E ↔ x ∈ E)
    (hgap : ∀ a b, IsGap E a b → b - a < π)
    (h3 : ∀ a b, IsGap E a b → vtxP K a = vtxM K b) :
    K = ⋂ ψ ∈ E, hpLe ψ (supportFn K ψ) := by
  refine Subset.antisymm (fun p hp => mem_iInter₂.2 fun ψ _ => le_supportFn hK hp ψ) ?_
  intro p hp
  have hpE : ∀ ψ ∈ E, ⟪p, u ψ⟫ ≤ supportFn K ψ := fun ψ hψ => mem_iInter₂.1 hp ψ hψ
  refine mem_of_forall_inner_le_supportFn hK hconv hne fun ψ => ?_
  by_cases hψ : ψ ∈ E
  · exact hpE ψ hψ
  · obtain ⟨a, b, hg, hψab⟩ := lem234_exists_gap hE hEne hper hψ
    have hπ := hgap a b hg
    have h0 := lem234_sigma_gap_eq_zero hK hne hg.1 hπ (h3 a b hg)
    exact lem234_inner_le_of_ends hK hne hg.1 hπ h0 (hpE a hg.2.1) (hpE b hg.2.2.1)
      ⟨hψab.1.le, hψab.2.le⟩

/-- A direction `ψ ∈ E` cannot satisfy `sin (ψ − a) > 0` and `sin (ψ − b) < 0` for a gap
`(a, b)`. -/
theorem lem234_not_both {E : Set ℝ} (hper : ∀ x, x + 2 * π ∈ E ↔ x ∈ E) {a b : ℝ}
    (hg : IsGap E a b) {ψ : ℝ} (hψ : ψ ∈ E) (h1 : 0 < sin (ψ - a))
    (h2 : sin (ψ - b) < 0) : False := by
  have hpi := pi_pos
  set ψ' := toIcoMod two_pi_pos a ψ
  have hmem : ψ' ∈ Ico a (a + 2 * π) := toIcoMod_mem_Ico two_pi_pos a ψ
  have heq : ψ - toIcoDiv two_pi_pos a ψ • (2 * π) = ψ' := self_sub_toIcoDiv_zsmul _ _ _
  rw [zsmul_eq_mul] at heq
  set k := toIcoDiv two_pi_pos a ψ
  have hψ'E : ψ' ∈ E := by
    rw [← heq, show ψ - k * (2 * π) = ψ + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      lem234_mem_shift hper]
    exact hψ
  have hsin : ∀ c : ℝ, sin (ψ - c) = sin (ψ' - c) := by
    intro c
    rw [← heq, show ψ - k * (2 * π) - c = ψ - c + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      sin_add_int_mul_two_pi]
  rw [hsin] at h1 h2
  have hlt : ψ' - a < π := by
    by_contra hge
    push Not at hge
    have : sin (ψ' - a) ≤ 0 := by
      rw [show ψ' - a = (ψ' - a - 2 * π) + 2 * π by ring, sin_add_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hmem.2]) (by linarith)
    linarith
  have hgt : a < ψ' := by
    rcases eq_or_lt_of_le hmem.1 with h | h
    · rw [← h, sub_self, sin_zero] at h1; exact absurd h1 (lt_irrefl 0)
    · exact h
  have hab := hg.1
  have hltb : ψ' < b := by
    by_contra hge
    push Not at hge
    have : 0 ≤ sin (ψ' - b) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith
  exact hg.2.2.2 ψ' ⟨hgt, hltb⟩ hψ'E

/-- **Lemma 2.3.4**, (1) ⟹ (3): if `K = ⋂_{ψ ∈ E} H_K(ψ)`, then `v^+_K(a) = v^-_K(b)` for every
gap `(a, b)`. -/
theorem lem234_vertex_eq_of_iInter (hK : IsCompact K) (hne : K.Nonempty) {E : Set ℝ}
    (hper : ∀ x, x + 2 * π ∈ E ↔ x ∈ E) (hgap : ∀ a b, IsGap E a b → b - a < π)
    (h1 : K = ⋂ ψ ∈ E, hpLe ψ (supportFn K ψ)) {a b : ℝ} (hg : IsGap E a b) :
    vtxP K a = vtxM K b := by
  have hπ := hgap a b hg
  have hab := hg.1
  have hs : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) hπ
  set P := vtxP K a
  set Q := vtxM K b
  set V := vtx2 K a b
  have hVa : ⟪V, u a⟫ = supportFn K a := inner_vtx2_u_left K a b
  have hVb : ⟪V, u b⟫ = supportFn K b := inner_vtx2_u_right K hs.ne'
  have hPa : ⟪P, u a⟫ = supportFn K a := inner_vtxP_u K a
  have hQb : ⟪Q, u b⟫ = supportFn K b := inner_vtxM_u K b
  -- `V − P = λ v_a`, `Q − V = μ v_b`
  set l := ⟪V - P, v a⟫
  set m := ⟪Q - V, v b⟫
  have hVP : V - P = l • v a := by
    have h := decomp_u_v a (V - P)
    rwa [inner_sub_left, hVa, hPa, sub_self, zero_smul, zero_add] at h
  have hQV : Q - V = m • v b := by
    have h := decomp_u_v b (Q - V)
    rwa [inner_sub_left, hQb, hVb, sub_self, zero_smul, zero_add] at h
  have hl : 0 ≤ l := by
    have h1 : ⟪V - P, u b⟫ = l * sin (b - a) := by
      rw [hVP, real_inner_smul_left, inner_v_u_eq_sin]
    have h2 : ⟪P, u b⟫ ≤ supportFn K b := le_supportFn hK (vtxP_mem hK hne a) b
    rw [inner_sub_left, hVb] at h1
    nlinarith
  have hm : 0 ≤ m := by
    have h1 : ⟪Q - V, u a⟫ = -(m * sin (b - a)) := by
      rw [hQV, real_inner_smul_left, inner_v_u_eq_sin, show a - b = -(b - a) by ring, sin_neg]
      ring
    have h2 : ⟪Q, u a⟫ ≤ supportFn K a := le_supportFn hK (vtxM_mem hK hne b) a
    rw [inner_sub_left, hVa] at h1
    nlinarith
  -- `V ∈ K`
  have hVK : V ∈ K := by
    rw [h1]
    refine mem_iInter₂.2 fun ψ hψ => ?_
    show ⟪V, u ψ⟫ ≤ supportFn K ψ
    by_contra hgt
    push Not at hgt
    have hP' : ⟪P, u ψ⟫ ≤ supportFn K ψ := le_supportFn hK (vtxP_mem hK hne a) ψ
    have hQ' : ⟪Q, u ψ⟫ ≤ supportFn K ψ := le_supportFn hK (vtxM_mem hK hne b) ψ
    have e1 : ⟪V, u ψ⟫ - ⟪P, u ψ⟫ = l * sin (ψ - a) := by
      rw [← inner_sub_left, hVP, real_inner_smul_left, inner_v_u_eq_sin]
    have e2 : ⟪Q, u ψ⟫ - ⟪V, u ψ⟫ = m * sin (ψ - b) := by
      rw [← inner_sub_left, hQV, real_inner_smul_left, inner_v_u_eq_sin]
    have hsa : 0 < sin (ψ - a) := by
      by_contra hle; push Not at hle; nlinarith [mul_nonpos_of_nonneg_of_nonpos hl hle]
    have hsb : sin (ψ - b) < 0 := by
      by_contra hle; push Not at hle; nlinarith [mul_nonneg hm hle]
    exact lem234_not_both hper hg hψ hsa hsb
  -- hence `P = V = Q`
  have hl0 : l = 0 := by
    have hle : ⟪V, v a⟫ ≤ edgeMax K a := inner_v_le_edgeMax hK ⟨hVK, hVa⟩
    have : l = ⟪V, v a⟫ - edgeMax K a := by
      show ⟪V - P, v a⟫ = _; rw [inner_sub_left, inner_vtxP_v]
    linarith
  have hm0 : m = 0 := by
    have hle : edgeMin K b ≤ ⟪V, v b⟫ := edgeMin_le_inner_v hK ⟨hVK, hVb⟩
    have : m = edgeMin K b - ⟪V, v b⟫ := by
      show ⟪Q - V, v b⟫ = _; rw [inner_sub_left, inner_vtxM_v]
    linarith
  rw [hl0, zero_smul, sub_eq_zero] at hVP
  rw [hm0, zero_smul, sub_eq_zero] at hQV
  rw [← hVP, hQV]

/-! ## Lemma 2.3.4 -/

/-- **Lemma 2.3.4** (Gaps between supporting directions). Let `E` be a nonempty closed
`2π`-periodic set of directions whose gaps are all shorter than `π`. For a convex body `K` the
following are equivalent: `K = ⋂_{ψ ∈ E} H_K(ψ)`; `σ_K(S¹ ∖ E) = 0`;
`v^+_K(a) = v^-_K(b)` for every gap `(a, b)`. Moreover the common vertex supports every
direction in each gap (`lem234_supportFn_gap`). -/
theorem lem234 (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty) {E : Set ℝ}
    (hE : IsClosed E) (hEne : E.Nonempty) (hper : ∀ x, x + 2 * π ∈ E ↔ x ∈ E)
    (hgap : ∀ a b, IsGap E a b → b - a < π) :
    List.TFAE [K = ⋂ ψ ∈ E, hpLe ψ (supportFn K ψ), sigmaK K Eᶜ = 0,
      ∀ a b, IsGap E a b → vtxP K a = vtxM K b] := by
  tfae_have 1 → 3 := fun h1 a b hg => lem234_vertex_eq_of_iInter hK hne hper hgap h1 hg
  tfae_have 3 → 1 := lem234_iInter_of_vertex_eq hK hconv hne hE hEne hper hgap
  tfae_have 2 → 3 := fun h2 a b hg =>
    ((lem234_vertex_eq_iff_sigma hK hne hg.1 (hgap a b hg)).2
      (measure_mono_null (fun x hx => hg.2.2.2 x hx) h2))
  tfae_have 3 → 2 := by
    intro h3
    refine measure_null_of_locally_null _ fun x hx => ?_
    obtain ⟨a, b, hg, hxab⟩ := lem234_exists_gap hE hEne hper hx
    refine ⟨Ioo a b, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hxab.1 hxab.2), ?_⟩
    exact lem234_sigma_gap_eq_zero hK hne hg.1 (hgap a b hg) (h3 a b hg)
  tfae_finish

/-- **Lemma 2.3.4**, last sentence, for a gap of `E` under the conditions of the lemma. -/
theorem lem234_common_vertex (hK : IsCompact K) (hne : K.Nonempty) {E : Set ℝ}
    (hgap : ∀ a b, IsGap E a b → b - a < π) (h3 : ∀ a b, IsGap E a b → vtxP K a = vtxM K b)
    {a b : ℝ} (hg : IsGap E a b) {ψ : ℝ} (hψ : ψ ∈ Icc a b) :
    supportFn K ψ = ⟪vtxP K a, u ψ⟫ :=
  lem234_supportFn_gap hK hne hg.1
    (lem234_sigma_gap_eq_zero hK hne hg.1 (hgap a b hg) (h3 a b hg)) hψ

end AngledSofa.Paper
