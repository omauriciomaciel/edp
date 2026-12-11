module

public import EDP.Laplace.SeparacaoVariaveis
public import Mathlib.Tactic.Ring

/-! # Ex03 - Disco com um modo

Resolução: `notebooks/04_laplace/01_separacao_variaveis.ipynb`, Ex03.

`u(1, θ) = cos 2θ`. A solução é a série do disco com só `A_2 = 1`, que fica igual à
forma do notebook, `r² cos 2θ`.
-/

open Real

public section

namespace EDP.Laplace

noncomputable def ex03A (n : ℕ) : ℝ := if n = 2 then 1 else 0

theorem ex03_forma (r θ : ℝ) : disco 0 ex03A (fun _ => 0) 3 r θ = r ^ 2 * cos (2 * θ) := by
  simp [disco, ex03A, Finset.sum_range_succ]

theorem ex03_laplace (r θ : ℝ) :
    deriv (fun r => r * deriv (fun r => disco 0 ex03A (fun _ => 0) 3 r θ) r) r * r
      + deriv (fun θ => deriv (fun θ => disco 0 ex03A (fun _ => 0) 3 r θ) θ) θ = 0 :=
  disco_laplace 0 ex03A _ 3 r θ

theorem ex03_borda (θ : ℝ) : disco 0 ex03A (fun _ => 0) 3 1 θ = cos (2 * θ) := by
  rw [ex03_forma, one_pow, one_mul]

end EDP.Laplace
