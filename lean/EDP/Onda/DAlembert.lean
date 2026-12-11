module

public import EDP.Basico
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring

/-! # Equação da onda: fórmula de d'Alembert

Resolução: `notebooks/02_onda/01_dalembert.ipynb`, Ex01 a Ex04.

`u_tt = c² u_xx` com `u(x, 0) = f(x)` e `u_t(x, 0) = g(x)`. Com `G` uma primitiva
de `g`, a integral de d'Alembert vira `G(x + ct) - G(x - ct)`:

  u(x, t) = (f(x + ct) + f(x - ct))/2 + (G(x + ct) - G(x - ct))/(2c)

Aqui se prova que toda `φ(x + ct) + ψ(x - ct)` resolve a EDP, que a fórmula
acima é dessa forma e que ela satisfaz as duas condições iniciais.
-/

public section

namespace EDP.Onda

/-- Toda soma de ondas viajantes `φ(x + ct) + ψ(x - ct)` resolve `u_tt = c² u_xx`. -/
theorem onda (φ ψ : ℝ → ℝ) (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ))
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ)) (c x t : ℝ) :
    deriv (fun t => deriv (fun t => φ (x + c * t) + ψ (x - c * t)) t) t
      = c ^ 2 * deriv (fun x => deriv (fun x => φ (x + c * t) + ψ (x - c * t)) x) x := by
  have ut : ∀ t, deriv (fun t => φ (x + c * t) + ψ (x - c * t)) t
      = deriv φ (x + c * t) * c + deriv ψ (x - c * t) * -c := fun t =>
    ((hasDerivAt_comp_add_mul hφ x c t).add (hasDerivAt_comp_sub_mul hψ x c t)).deriv
  have ux : ∀ x, deriv (fun x => φ (x + c * t) + ψ (x - c * t)) x
      = deriv φ (x + c * t) + deriv ψ (x - c * t) := fun x =>
    ((hasDerivAt_comp_add_const hφ (c * t) x).add (hasDerivAt_comp_sub_const hψ (c * t) x)).deriv
  have utt : HasDerivAt (fun t => deriv φ (x + c * t) * c + deriv ψ (x - c * t) * -c)
      (deriv (deriv φ) (x + c * t) * c * c + deriv (deriv ψ) (x - c * t) * -c * -c) t :=
    ((hasDerivAt_comp_add_mul hφ' x c t).mul_const c).add ((hasDerivAt_comp_sub_mul hψ' x c t).mul_const (-c))
  have uxx : HasDerivAt (fun x => deriv φ (x + c * t) + deriv ψ (x - c * t))
      (deriv (deriv φ) (x + c * t) + deriv (deriv ψ) (x - c * t)) x :=
    (hasDerivAt_comp_add_const hφ' (c * t) x).add (hasDerivAt_comp_sub_const hψ' (c * t) x)
  simp_rw [ut, ux]
  rw [utt.deriv, uxx.deriv]
  ring

/-- Solução de d'Alembert, com `G` uma primitiva da velocidade inicial `g`. -/
@[expose] noncomputable def dalembert (f G : ℝ → ℝ) (c x t : ℝ) : ℝ :=
  (f (x + c * t) + f (x - c * t)) / 2 + (G (x + c * t) - G (x - c * t)) / (2 * c)

theorem dalembert_onda (f G : ℝ → ℝ) (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hG : Differentiable ℝ G) (hG' : Differentiable ℝ (deriv G)) (c x t : ℝ) :
    deriv (fun t => deriv (fun t => dalembert f G c x t) t) t
      = c ^ 2 * deriv (fun x => deriv (fun x => dalembert f G c x t) x) x := by
  -- d'Alembert é φ(x + ct) + ψ(x - ct) com φ = f/2 + G/(2c) e ψ = f/2 - G/(2c)
  have hu : ∀ x t, dalembert f G c x t
      = (f (x + c * t) / 2 + G (x + c * t) / (2 * c)) + (f (x - c * t) / 2 - G (x - c * t) / (2 * c)) := by
    intro x t
    unfold dalembert
    ring
  have dφ : deriv (fun z => f z / 2 + G z / (2 * c)) = fun z => deriv f z / 2 + deriv G z / (2 * c) := by
    funext z
    exact (((hf z).hasDerivAt.div_const 2).add ((hG z).hasDerivAt.div_const (2 * c))).deriv
  have dψ : deriv (fun z => f z / 2 - G z / (2 * c)) = fun z => deriv f z / 2 - deriv G z / (2 * c) := by
    funext z
    exact (((hf z).hasDerivAt.div_const 2).sub ((hG z).hasDerivAt.div_const (2 * c))).deriv
  simp only [hu]
  exact onda (fun z => f z / 2 + G z / (2 * c)) (fun z => f z / 2 - G z / (2 * c))
    ((hf.div_const 2).add (hG.div_const (2 * c)))
    (by rw [dφ]; exact (hf'.div_const 2).add (hG'.div_const (2 * c)))
    ((hf.div_const 2).sub (hG.div_const (2 * c)))
    (by rw [dψ]; exact (hf'.div_const 2).sub (hG'.div_const (2 * c))) c x t

/-- Posição inicial: `u(x, 0) = f(x)`. -/
theorem dalembert_inicial (f G : ℝ → ℝ) (c x : ℝ) : dalembert f G c x 0 = f x := by
  unfold dalembert
  simp only [mul_zero, add_zero, sub_zero, sub_self, zero_div]
  ring

/-- Velocidade inicial: `u_t(x, 0) = G'(x) = g(x)`. -/
theorem dalembert_velocidade (f G : ℝ → ℝ) (hf : Differentiable ℝ f) (hG : Differentiable ℝ G)
    {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    deriv (fun t => dalembert f G c x t) 0 = deriv G x := by
  have h : HasDerivAt
      (fun t => (f (x + c * t) + f (x - c * t)) / 2 + (G (x + c * t) - G (x - c * t)) / (2 * c))
      ((deriv f (x + c * 0) * c + deriv f (x - c * 0) * -c) / 2
        + (deriv G (x + c * 0) * c - deriv G (x - c * 0) * -c) / (2 * c)) 0 :=
    (((hasDerivAt_comp_add_mul hf x c 0).add (hasDerivAt_comp_sub_mul hf x c 0)).div_const 2).add
      (((hasDerivAt_comp_add_mul hG x c 0).sub (hasDerivAt_comp_sub_mul hG x c 0)).div_const (2 * c))
  unfold dalembert
  rw [h.deriv]
  simp only [mul_zero, add_zero, sub_zero]
  calc _ = deriv G x * (2 * c) / (2 * c) := by ring
    _ = deriv G x := by rw [mul_div_assoc, div_self (mul_ne_zero two_ne_zero hc), mul_one]

end EDP.Onda
