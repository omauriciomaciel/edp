module

public import EDP.Laplace.SeparacaoVariaveis
public import Mathlib.Tactic.Ring

/-! # Ex04 - Disco com f(θ) = θ²

Resolução: `notebooks/04_laplace/01_separacao_variaveis.ipynb`, Ex04.

`u(1, θ) = θ²` em `[-π, π]`. A solução do notebook é a série do disco com
`α = π²/3`, `A_n = 4(-1)ⁿ/n²` e `B_n = 0`, truncada em 8 modos (`n < 9`; o termo
`n = 0` é nulo). No centro vale a propriedade da média: `u(0) = π²/3`.
-/

open Real

public section

namespace EDP.Laplace

noncomputable def ex04A (n : ℕ) : ℝ := 4 * (-1) ^ n / n ^ 2

theorem ex04_laplace (r θ : ℝ) :
    deriv (fun r => r * deriv (fun r => disco (π ^ 2 / 3) ex04A (fun _ => 0) 9 r θ) r) r * r
      + deriv (fun θ => deriv (fun θ => disco (π ^ 2 / 3) ex04A (fun _ => 0) 9 r θ) θ) θ = 0 :=
  disco_laplace _ ex04A _ 9 r θ

/-- Propriedade da média: no centro, `u` vale a média `π²/3` de `θ²` na borda. -/
theorem ex04_centro (θ : ℝ) : disco (π ^ 2 / 3) ex04A (fun _ => 0) 9 0 θ = π ^ 2 / 3 := by
  simp [disco, ex04A, Finset.sum_range_succ']

end EDP.Laplace
