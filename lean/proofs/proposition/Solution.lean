import Target

open Matrix Finset

private noncomputable def fiberScale (G : Type) [Fintype G] : ℂ :=
  ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹

private theorem sum_graph {G : Type} [Fintype G] [DecidableEq G]
    {R : Type} [Semiring R] (f : G → G) (c : R) :
    (∑ p : G × G, if p.2 = f p.1 then c else 0) = (Fintype.card G : R) * c := by
  rw [Fintype.sum_prod_type]
  simp

private theorem scale_norm {G : Type} [Fintype G] (hcard : 0 < Fintype.card G) :
    (Fintype.card G : ℂ) * (star (fiberScale G) * fiberScale G) = 1 := by
  let a := Real.sqrt (Fintype.card G : ℝ)
  have ha : a ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hcard)).ne'
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have ha2 : (a : ℂ) ^ 2 = (Fintype.card G : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ Fintype.card G by positivity)
  change (Fintype.card G : ℂ) * (star ((a : ℂ)⁻¹) * (a : ℂ)⁻¹) = 1
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← ha2]
  field_simp

private theorem fiber_ortho {G : Type} [Fintype G] [DecidableEq G] (hcard : 0 < Fintype.card G)
    (f : G → G → G) (hf : ∀ x, Function.Injective (fun m => f m x)) :
    sf_Orthonormal (fun (m : G) (p : G × G) =>
      if p.2 = f m p.1 then fiberScale G else 0) := by
  intro m n
  by_cases hmn : m = n
  · subst n
    rw [ite_eq_left rfl]
    unfold dotProduct
    calc
      _ = ∑ p : G × G, if p.2 = f m p.1 then star (fiberScale G) * fiberScale G else 0 := by
        apply sum_congr rfl
        intro p _
        by_cases hp : p.2 = f m p.1 <;> simp [hp]
      _ = _ := by rw [sum_graph, scale_norm hcard]
  · rw [ite_eq_right hmn]
    unfold dotProduct
    refine sum_eq_zero fun p _ => ?_
    by_cases hp : p.2 = f m p.1
    · have hn : f m p.1 ≠ f n p.1 := fun hh => hmn (hf p.1 hh)
      simp [hp, hn]
    · simp [hp]

private theorem basis_ortho {G : Type} [Fintype G] [DecidableEq G] :
    sf_Orthonormal (sf_qbar G) := by
  intro m n
  unfold dotProduct sf_qbar
  calc
    _ = ∑ p : G × G, if p = (m, m) then sf_ket (n, n) p else 0 := by
      apply sum_congr rfl
      intro p _
      by_cases hp : p = (m, m) <;> simp [sf_ket, hp]
    _ = _ := by simp [sf_ket]

private theorem eq_translate {G : Type} [AddCommGroup G] (a b c : G) :
    a = b + c ↔ a - c = b := sub_eq_iff_eq_add.symm

private theorem eq_translate_left {G : Type} [AddCommGroup G] (a b c : G) :
    a = b + c ↔ a - b = c := by rw [add_comm b, eq_translate]

private theorem translation_ortho {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : G) : (sf_Q G k)ᵀ * sf_Q G k = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ l : G, (if i = l + k then (1:ℝ) else 0) * (if j = l + k then 1 else 0)) = _
  simp only [eq_translate, ite_mul, one_mul, zero_mul]
  simp [sub_left_inj, eq_comm]

private theorem gate_vec {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (i j : G) : sf_qvec G i j = ((sf_S i j : ℝ) : ℂ) • sf_qbar G (sf_mu i j) := by
  ext p
  simp [sf_qvec, sf_Q, sf_S, sf_qbar, sf_mu, eq_translate_left, eq_comm]
  simp_rw [apply_ite (fun v : G × G → ℂ => v p), Pi.zero_apply]
  simp

private theorem fiber_count {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : G) : sf_N G m = Fintype.card G := by
  unfold sf_N
  rw [card_eq_sum_ones, sum_filter]
  simp only [sf_mu, sub_eq_iff_eq_add, add_comm m]
  simpa using (sum_graph (fun x : G => x + m) (1 : ℕ))

private theorem t_entry {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : G) (p : G × G) : sf_t G m p = if p.2 = p.1 + m then fiberScale G else 0 := by
  rcases p with ⟨x, y⟩
  simp [sf_t, sf_ket, fiberScale, Prod.mk.injEq, ite_and]

private theorem s_entry {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : G) (p : G × G) : sf_s G m p = if p.2 = m - p.1 then fiberScale G else 0 := by
  rcases p with ⟨x, y⟩
  simp [sf_s, sf_ket, fiberScale, Prod.mk.injEq, ite_and]

private theorem projector_entry {G : Type} [Fintype G] [DecidableEq G]
    (a b : G) (c : ℂ) :
    (∑ m : G, (if a = m then c else 0) * star (if b = m then c else 0)) =
      if a = b then c * star c else 0 := by
  simp only [ite_mul, zero_mul]
  by_cases hab : a = b <;> simp [eq_comm, hab]

private theorem transpose_identity {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    sf_ptB (∑ m, sf_proj (sf_s G m)) = ∑ m, sf_proj (sf_t G m) := by
  ext x y
  simp only [sf_ptB, Matrix.sum_apply, sf_proj, s_entry, t_entry]
  simp only [eq_sub_iff_add_eq, eq_translate_left, add_comm y.2 x.1, add_comm x.2 y.1]
  rw [projector_entry, projector_entry]
  have heq : (x.1 + y.2 = y.1 + x.2) ↔ (x.2 - x.1 = y.2 - y.1) := by
    constructor
    · intro h
      calc
        x.2 - x.1 = (y.1 + x.2) - x.1 - y.1 := by abel
        _ = y.2 - y.1 := by rw [← h]; abel
    · intro h
      calc
        x.1 + y.2 = (y.2 - y.1) + x.1 + y.1 := by abel
        _ = y.1 + x.2 := by rw [← h]; abel
  simp only [heq]

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd hmin
  have hcard : 0 < Fintype.card (ZMod d) := by simpa [ZMod.card] using (show 0 < d by omega)
  refine ⟨translation_ortho, basis_ortho, gate_vec, ?_, ?_, ?_, ?_, transpose_identity⟩
  · intro m
    rw [fiber_count, ZMod.card]
  · intro i j
    rw [fiber_count, ZMod.card]
    simp [sf_S, show (d : ℝ) ≠ 0 by positivity]
  · have ht : sf_t (ZMod d) = fun m p => if p.2 = p.1 + m then fiberScale (ZMod d) else 0 := by
      funext m p
      exact t_entry m p
    rw [ht]
    exact fiber_ortho hcard (fun m x => x + m) (fun x a b h => add_left_cancel h)
  · have hs : sf_s (ZMod d) = fun m p => if p.2 = m - p.1 then fiberScale (ZMod d) else 0 := by
      funext m p
      exact s_entry m p
    rw [hs]
    exact fiber_ortho hcard (fun m x => m - x) (fun x a b h => sub_left_inj.mp h)
