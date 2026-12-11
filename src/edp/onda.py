"""Equação da onda u_tt = c² u_xx na reta: fórmula de d'Alembert."""
from sympy import Dummy, integrate
from sympy.parsing.latex import parse_latex

from .parsing import t, x
from .verificacao import e_zero


def dalembert(f, g, c):
    """u(x, t) com u(x, 0) = f(x) e u_t(x, 0) = g(x), f e g em LaTeX na variável x:

    u = (f(x + ct) + f(x - ct))/2 + 1/(2c) ∫_{x-ct}^{x+ct} g(z) dz
    """
    f, g = parse_latex(f), parse_latex(g)
    z = Dummy('z')
    return (f.subs(x, x + c*t) + f.subs(x, x - c*t))/2 \
        + integrate(g.subs(x, z), (z, x - c*t, x + c*t))/(2*c)


def verifica_onda(u, f, g, c):
    """True se u resolve u_tt = c² u_xx com u(x, 0) = f e u_t(x, 0) = g (LaTeX em x)."""
    f, g = parse_latex(f), parse_latex(g)
    return (e_zero(u.diff(t, 2) - c**2*u.diff(x, 2))
            and e_zero(u.subs(t, 0) - f)
            and e_zero(u.diff(t).subs(t, 0) - g))
