module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Ring

/-! # Equação do calor: separação de variáveis

Resolução: `notebooks/03_calor/01_separacao_variaveis.ipynb`, Ex01 a Ex04.

`u_t = k u_xx` numa barra `[0, L]`. Cada modo `b e^{-k a² t} sin(a x)` (ou com
`cos`) resolve a EDP. Com `a L = n π` ele também satisfaz o contorno de Dirichlet
(`sin`) ou de Neumann (`cos`). Aqui se prova isso para a soma de `N` modos com
coeficientes quaisquer, que é exatamente o que o notebook calcula:

* `serieSeno`: `α + β x + Σ b_n e^{-k a_n² t} sin(a_n x)`, com `u(0) = α` e
  `u(L) = α + β L` (Dirichlet; `α = T₀`, `β = (T₁ - T₀)/L`).
* `serieCosseno`: `α + Σ b_n e^{-k a_n² t} cos(a_n x)`, com `u_x = 0` nos extremos
  (Neumann).

O índice começa em 0. Com `a_n = n π / L` o termo `n = 0` do seno é nulo e o do
cosseno é constante, então somar `N + 1` termos aqui equivale a `N` modos do notebook.
-/

open Real

public section

namespace EDP.Calor

/-- `∂/∂t (b e^{-l t} S) = -l (b e^{-l t} S)`. -/
theorem temporal (l b S t : ℝ) :
    HasDerivAt (fun t => b * exp (-l * t) * S) (-l * (b * exp (-l * t) * S)) t := by
  have h : HasDerivAt (fun t => -l * t) (-l) t := by
    have := (hasDerivAt_id' t).const_mul (-l)
    rwa [mul_one] at this
  convert (h.exp.const_mul b).mul_const S using 1
  ring

theorem linear (a x : ℝ) : HasDerivAt (fun x => a * x) a x := by
  have := (hasDerivAt_id' x).const_mul a
  rwa [mul_one] at this

/-- `∂/∂x (c sin(a x)) = a c cos(a x)`. -/
theorem seno_x (a c x : ℝ) : HasDerivAt (fun x => c * sin (a * x)) (a * c * cos (a * x)) x := by
  convert (linear a x).sin.const_mul c using 1
  ring

/-- `∂/∂x (c cos(a x)) = -a c sin(a x)`. -/
theorem cosseno_x (a c x : ℝ) : HasDerivAt (fun x => c * cos (a * x)) (-a * c * sin (a * x)) x := by
  convert (linear a x).cos.const_mul c using 1
  ring

/-! ## Contorno de Dirichlet: série de senos -/

/-- `α + β x + Σ_{n < N} b_n e^{-k a_n² t} sin(a_n x)`. -/
noncomputable def serieSeno (k α β : ℝ) (a b : ℕ → ℝ) (N : ℕ) (x t : ℝ) : ℝ :=
  α + β * x + ∑ n ∈ Finset.range N, b n * exp (-(k * a n ^ 2) * t) * sin (a n * x)

theorem serieSeno_calor (k α β : ℝ) (a b : ℕ → ℝ) (N : ℕ) (x t : ℝ) :
    deriv (fun t => serieSeno k α β a b N x t) t
      = k * deriv (fun x => deriv (fun x => serieSeno k α β a b N x t) x) x := by
  unfold serieSeno
  have ht : HasDerivAt
      (fun t => α + β * x + ∑ n ∈ Finset.range N, b n * exp (-(k * a n ^ 2) * t) * sin (a n * x))
      (0 + ∑ n ∈ Finset.range N, -(k * a n ^ 2) * (b n * exp (-(k * a n ^ 2) * t) * sin (a n * x))) t :=
    (hasDerivAt_const t (α + β * x)).add
      (HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range N) => temporal (k * a n ^ 2) (b n) (sin (a n * x)) t)
  have ux : ∀ x, deriv
      (fun x => α + β * x + ∑ n ∈ Finset.range N, b n * exp (-(k * a n ^ 2) * t) * sin (a n * x)) x
      = β + ∑ n ∈ Finset.range N, a n * (b n * exp (-(k * a n ^ 2) * t)) * cos (a n * x) := by
    intro x
    have hl : HasDerivAt (fun x => α + β * x) β x := (linear β x).const_add α
    have h : HasDerivAt
        (fun x => α + β * x + ∑ n ∈ Finset.range N, b n * exp (-(k * a n ^ 2) * t) * sin (a n * x))
        (β + ∑ n ∈ Finset.range N, a n * (b n * exp (-(k * a n ^ 2) * t)) * cos (a n * x)) x :=
      hl.add (HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range N) =>
        seno_x (a n) (b n * exp (-(k * a n ^ 2) * t)) x)
    exact h.deriv
  have uxx : HasDerivAt
      (fun x => β + ∑ n ∈ Finset.range N, a n * (b n * exp (-(k * a n ^ 2) * t)) * cos (a n * x))
      (0 + ∑ n ∈ Finset.range N,
        -a n * (a n * (b n * exp (-(k * a n ^ 2) * t))) * sin (a n * x)) x :=
    (hasDerivAt_const x β).add (HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range N) =>
      cosseno_x (a n) (a n * (b n * exp (-(k * a n ^ 2) * t))) x)
  rw [ht.deriv]
  simp_rw [ux]
  rw [uxx.deriv, zero_add, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

theorem serieSeno_esquerda (k α β : ℝ) (a b : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    serieSeno k α β a b N 0 t = α := by
  simp [serieSeno]

theorem serieSeno_direita (k α β : ℝ) (a b : ℕ → ℝ) (N : ℕ) {L : ℝ}
    (ha : ∀ n : ℕ, a n * L = n * π) (t : ℝ) :
    serieSeno k α β a b N L t = α + β * L := by
  simp [serieSeno, ha]

/-- Em `t = 0` sobra a série de senos de `f`: é aí que entram os coeficientes de Fourier. -/
theorem serieSeno_inicial (k α β : ℝ) (a b : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    serieSeno k α β a b N x 0 = α + β * x + ∑ n ∈ Finset.range N, b n * sin (a n * x) := by
  simp [serieSeno]

/-! ## Contorno de Neumann: série de cossenos -/

/-- `α + Σ_{n < N} b_n e^{-k a_n² t} cos(a_n x)`. -/
noncomputable def serieCosseno (k α : ℝ) (a b : ℕ → ℝ) (N : ℕ) (x t : ℝ) : ℝ :=
  α + ∑ n ∈ Finset.range N, b n * exp (-(k * a n ^ 2) * t) * cos (a n * x)

/-- Fluxo `u_x`: série de senos, nula nos extremos. -/
theorem serieCosseno_x (k α : ℝ) (a b : ℕ → ℝ) (N : ℕ) (x t : ℝ) :
    deriv (fun x => serieCosseno k α a b N x t) x
      = ∑ n ∈ Finset.range N, -a n * (b n * exp (-(k * a n ^ 2) * t)) * sin (a n * x) := by
  unfold serieCosseno
  have h : HasDerivAt
      (fun x => α + ∑ n ∈ Finset.range N, b n * exp (-(k * a n ^ 2) * t) * cos (a n * x))
      (0 + ∑ n ∈ Finset.range N, -a n * (b n * exp (-(k * a n ^ 2) * t)) * sin (a n * x)) x :=
    (hasDerivAt_const x α).add (HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range N) =>
      cosseno_x (a n) (b n * exp (-(k * a n ^ 2) * t)) x)
  rw [h.deriv, zero_add]

theorem serieCosseno_calor (k α : ℝ) (a b : ℕ → ℝ) (N : ℕ) (x t : ℝ) :
    deriv (fun t => serieCosseno k α a b N x t) t
      = k * deriv (fun x => deriv (fun x => serieCosseno k α a b N x t) x) x := by
  simp_rw [serieCosseno_x]
  unfold serieCosseno
  have ht : HasDerivAt
      (fun t => α + ∑ n ∈ Finset.range N, b n * exp (-(k * a n ^ 2) * t) * cos (a n * x))
      (0 + ∑ n ∈ Finset.range N, -(k * a n ^ 2) * (b n * exp (-(k * a n ^ 2) * t) * cos (a n * x))) t :=
    (hasDerivAt_const t α).add
      (HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range N) => temporal (k * a n ^ 2) (b n) (cos (a n * x)) t)
  have uxx : HasDerivAt
      (fun x => ∑ n ∈ Finset.range N, -a n * (b n * exp (-(k * a n ^ 2) * t)) * sin (a n * x))
      (∑ n ∈ Finset.range N, a n * (-a n * (b n * exp (-(k * a n ^ 2) * t))) * cos (a n * x)) x :=
    HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range N) =>
      seno_x (a n) (-a n * (b n * exp (-(k * a n ^ 2) * t))) x
  rw [ht.deriv, uxx.deriv, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

theorem serieCosseno_fluxo_esquerda (k α : ℝ) (a b : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    deriv (fun x => serieCosseno k α a b N x t) 0 = 0 := by
  simp [serieCosseno_x]

theorem serieCosseno_fluxo_direita (k α : ℝ) (a b : ℕ → ℝ) (N : ℕ) {L : ℝ}
    (ha : ∀ n : ℕ, a n * L = n * π) (t : ℝ) :
    deriv (fun x => serieCosseno k α a b N x t) L = 0 := by
  simp [serieCosseno_x, ha]

end EDP.Calor
