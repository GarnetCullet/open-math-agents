import OMAStatements.S_mo_458671

-- Problem: mo-458671, every finite metric space embeds isometrically in a pseudo-Euclidean space.
-- Credit: @GarnetCullet
-- Answer: yes (the triangle inequality is not even needed). Fix a base point x0 and form the
-- symmetric matrix M a b = (d(x0,a)² + d(x0,b)² - d(a,b)²) / 2. By the spectral theorem
-- M a b = ∑_c U a c * λ_c * U b c. Put y a := (√|λ_c| * U a c)_c and s_c := sign λ_c (with
-- sign 0 := 1). Then ∑ s (y a)(y b) = M a b, so the form ∑ s v² gives
-- Q(y a - y b) = M a a + M b b - 2 M a b = d(a,b)², since M a a = d(x0,a)².

open Matrix

namespace OMA.P_mo_458671

lemma entry_eq {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X ℝ) (hM : M.IsHermitian)
    (a b : X) :
    M a b = ∑ c, (hM.eigenvectorUnitary : Matrix X X ℝ) a c * hM.eigenvalues c *
      (hM.eigenvectorUnitary : Matrix X X ℝ) b c := by
  have h := congrFun (congrFun hM.spectral_theorem a) b
  rw [h]
  simp [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.star_apply,
    Matrix.diagonal_apply]

end OMA.P_mo_458671

open OMA.P_mo_458671 in
theorem OMA.solution : type_of% @OMA.S_mo_458671.main := by
  intro X _ _
  classical
  by_cases hX : Nonempty X
  swap
  · exact ⟨fun _ => 1, fun _ => Or.inl rfl, fun a => (hX ⟨a⟩).elim,
      fun a => (hX ⟨a⟩).elim, fun a => (hX ⟨a⟩).elim⟩
  obtain ⟨x0⟩ := hX
  let M : Matrix X X ℝ := fun a b => (dist x0 a ^ 2 + dist x0 b ^ 2 - dist a b ^ 2) / 2
  have hM : M.IsHermitian := by
    refine Matrix.IsHermitian.ext fun a b => ?_
    simp only [M, star_trivial, dist_comm a b]
    ring
  let U : Matrix X X ℝ := hM.eigenvectorUnitary
  let ev : X → ℝ := hM.eigenvalues
  let e := Fintype.equivFin X
  let s : Fin (Fintype.card X) → ℝ := fun l => if 0 ≤ ev (e.symm l) then 1 else -1
  let y : X → Fin (Fintype.card X) → ℝ := fun a l => Real.sqrt |ev (e.symm l)| * U a (e.symm l)
  have hdot : ∀ a b, ∑ l, s l * y a l * y b l = M a b := by
    intro a b
    rw [entry_eq M hM a b, ← Equiv.sum_comp e.symm (fun c => U a c * ev c * U b c)]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsq : Real.sqrt |ev (e.symm l)| * Real.sqrt |ev (e.symm l)| = |ev (e.symm l)| :=
      Real.mul_self_sqrt (abs_nonneg _)
    have hs : s l * |ev (e.symm l)| = ev (e.symm l) := by
      simp only [s]
      split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.mp h)]; ring
    calc s l * y a l * y b l
        = (s l * (Real.sqrt |ev (e.symm l)| * Real.sqrt |ev (e.symm l)|)) *
            (U a (e.symm l) * U b (e.symm l)) := by simp only [y]; ring
      _ = U a (e.symm l) * ev (e.symm l) * U b (e.symm l) := by rw [hsq, hs]; ring
  have hQ : ∀ a b, ∑ l, s l * (y a l - y b l) ^ 2 = dist a b ^ 2 := by
    intro a b
    have hexp : ∑ l, s l * (y a l - y b l) ^ 2 =
        (∑ l, s l * y a l * y a l) + (∑ l, s l * y b l * y b l) -
          2 * ∑ l, s l * y a l * y b l := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hdot, hdot, hdot]
    simp only [M, dist_self]
    ring
  refine ⟨s, fun l => ?_, y, fun a b hab => ?_, hQ⟩
  · simp only [s]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have h := hQ a b
    rw [hab] at h
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero] at h
    have h2 : dist a b ^ 2 = 0 := h.symm
    exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
