"""Gráficos das soluções u(x, y)."""
from sympy.plotting import plot3d

from .parsing import x, y


def superficie(u, xlim=(-5, 5), ylim=(-5, 5), **kw):
    """Superfície z = u(x, y). kw vai direto para sympy.plotting.plot3d."""
    return plot3d(u, (x, *xlim), (y, *ylim), **kw)
