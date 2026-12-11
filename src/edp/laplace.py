"""Equação de Laplace por separação de variáveis: retângulo e disco unitário."""
from sympy import S, Symbol, cos, integrate, pi, sin, sinh

from .calor import seno_fourier
from .parsing import le, x, y
from .verificacao import e_zero

r = Symbol('r', positive=True)
theta = Symbol('theta')  # o mesmo símbolo que parse_latex devolve para \theta


def laplace_retangulo(f, a, b, N):
    """u_xx + u_yy = 0 em [0, a] x [0, b], com u(x, b) = f (LaTeX em x) e u = 0 nos outros lados:

    u = Σ b_m sinh(mπy/a)/sinh(mπb/a) sin(mπx/a), b_m os coeficientes de seno de f.
    """
    f = le(f)
    return sum(seno_fourier(f, a, m)/sinh(m*pi*b/a)*sinh(m*pi*y/a)*sin(m*pi*x/a) for m in range(1, N + 1))


def laplace_disco(f, N):
    """Δu = 0 no disco unitário, com u(1, θ) = f (LaTeX em θ, em [-π, π]), em polares:

    u = a_0/2 + Σ r^m (a_m cos mθ + b_m sin mθ), com a_m, b_m os coeficientes de Fourier de f.
    """
    f = le(f)
    a = [integrate(f*cos(m*theta), (theta, -pi, pi))/pi for m in range(N + 1)]
    b = [integrate(f*sin(m*theta), (theta, -pi, pi))/pi for m in range(N + 1)]
    return a[0]/2 + sum(r**m*(a[m]*cos(m*theta) + b[m]*sin(m*theta)) for m in range(1, N + 1))


def verifica_retangulo(u, a, b, f=None):
    """True se u_xx + u_yy = 0, u = 0 em x = 0, x = a, y = 0 e, com f, u(x, b) = f."""
    condicoes = [u.diff(x, 2) + u.diff(y, 2), u.subs(x, 0), u.subs(x, a), u.subs(y, 0)]
    if f is not None:
        condicoes.append(u.subs(y, b) - le(f))
    return all(e_zero(c) for c in condicoes)


def verifica_disco(u, f=None):
    """True se u_rr + u_r/r + u_θθ/r² = 0 e, com f, u(1, θ) = f."""
    condicoes = [u.diff(r, 2) + u.diff(r)/r + u.diff(theta, 2)/r**2]
    if f is not None:
        condicoes.append(u.subs(r, 1) - le(f))
    return all(e_zero(c) for c in condicoes)
