#!/usr/bin/env python3
"""Independent rational checks and deterministic vector figure sources."""
from fractions import Fraction as F
from itertools import combinations, product, accumulate
from pathlib import Path

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def tails(v):
    return [sum(v[i:]) for i in range(len(v))]


def dot(v, w):
    return sum(a*b for a, b in zip(v, w, strict=True))


def increasing(v):
    return all(a <= b for a, b in zip(v, v[1:]))


def agency(p, q, c=F(1)):
    assert sum(p) == sum(q) == 1 and min(p) > 0 and min(q) >= 0
    s = [1-b/a for a, b in zip(p, q)]
    P, Q = tails(p), tails(q)
    H = [1-b/a for a, b in zip(P, Q)]
    g, h = max(s), max(H)
    assert h <= g
    assert increasing(s) == all(p[i]*q[j] <= p[j]*q[i] for i, j in combinations(range(len(p)), 2))
    if g == 0:
        assert p == q
        return g, h
    assert (s[-1] == g) == (h == g)
    for rates, prob, best, ordered in [(s, p, g, False), (H, P, h, True)]:
        if best <= 0:
            assert all(a <= b for a, b in zip(P, Q))
            continue
        winners = [i for i, r in enumerate(rates) if r == best]
        z = [c/(best*a*len(winners)) if i in winners else F(0) for i, a in enumerate(prob)]
        wage = list(accumulate(z)) if ordered else z
        assert min(wage) >= 0 and (not ordered or increasing(wage))
        assert dot(p, wage) == c/best and dot(q, wage) == c*(1-best)/best
    return g, h


def menus(theta, mass):
    T, m = list(map(F, theta))+[F(0)], list(map(F, mass))
    N = len(m)
    W = tails(m)+[F(0)]
    v = [T[i] - W[i+1]*(T[i+1]-T[i])/m[i] for i in range(N)]
    def cut(a, b):
        return (W[a]*T[a]-W[b]*T[b])/(W[a]-W[b])
    # Pool adjacent violators, independent of the suffix-cut construction.
    stack = []
    for i in range(N):
        stack.append((m[i], v[i], 1))
        while len(stack) > 1 and stack[-2][1] > stack[-1][1]:
            a, z, k = stack.pop()
            b, t, l = stack.pop()
            stack.append((a+b, (a*z+b*t)/(a+b), k+l))
    r = [z for _, z, k in stack for _ in range(k)]
    d = [F(0)]+list(accumulate(a*(b-c) for a, b, c in zip(m, v, r)))
    x = [max(F(0), a) for a in r]
    assert d[-1] == 0 and min(d) == 0 and increasing(x)
    assert x[-1] == T[N-1] and all(a < b for a, b in zip(x[:-1], T))
    B = [min(cut(a, b) for b in range(a+1, N+1)) for a in range(N)]
    assert x == [max([F(0)]+B[:i+1]) for i in range(N)]
    for i in range(1, N):
        assert (x[i-1] < x[i]) == (B[i] > max([F(0)]+B[:i]))
        assert d[i]*(r[i]-r[i-1]) == 0
    def rent(y):
        return [F(0)]+list(accumulate((T[i+1]-T[i])*y[i] for i in range(N-1)))
    def profit(y, u):
        return dot(m, [t*a-a*a/2-b for t, a, b in zip(T, y, u)])
    u = rent(x)
    val = profit(x, u)
    assert dot(m, u) == sum(W[i+1]*(T[i+1]-T[i])*x[i] for i in range(N))
    assert all(u[i] >= u[j]+(T[i]-T[j])*x[j] for i,j in product(range(N), repeat=2))
    # Enumerate all consecutive partitions and optimize each block in isolation.
    opt = []
    for mask in range(1 << (N-1)):
        edges = [0]+[k for k in range(1,N) if mask & (1 << (k-1))]+[N]
        y = []
        for a,b in zip(edges,edges[1:]):
            y.extend([max(F(0), dot(m[a:b],v[a:b])/sum(m[a:b]))]*(b-a))
        if increasing(y):
            opt.append((profit(y, rent(y)), y))
    assert max(opt) == (val, x) and all(y == x for z,y in opt if z == val)
    def gap(y, extra):
        y = list(map(F, y))
        z = [a+extra for a in rent(y)]
        terms = (sum(a*(b-c)**2/2 for a,b,c in zip(m,y,x)),
                 sum(a*(b-c)*f for a,b,c,f in zip(m,x,r,y)),
                 sum(d[i]*(y[i]-y[i-1]) for i in range(1,N)), extra*W[0])
        assert min(terms) >= 0 and sum(terms) == val-profit(y,z)
        return terms
    gap(range(N), F(1,3))
    gap(T[:-1], F(0))
    return x, u, val, gap


def checks():
    count = feasible = tied = 0
    for a in range(1,8):
        for b in range(1,8-a):
            p = [F(k,8) for k in (a,b,8-a-b)]
            for i in range(9):
                for j in range(9-i):
                    q = [F(k,8) for k in (i,j,8-i-j)]
                    g, h = agency(p,q)
                    count += 1
                    if not g:
                        continue
                    for w in product((0,1,3),repeat=3):
                        C = dot(p,w)
                        D = C-dot(q,w)
                        c = F(1,4)
                        if D < c:
                            continue
                        feasible += 1
                        short = [g-1+t/s for s,t in zip(p,q)]
                        assert g*C-c == D-c+dot([a*b for a,b in zip(p,w)],short)
                        assert (g*C == c) == (D == c and all(a*b == 0 for a,b in zip(w,short)))
                        tied += int(g*C == c)
                        if increasing(w):
                            assert h*C >= c
    print(f"PASS agency | {count} distribution pairs | {feasible} feasible grid wages | {tied} attainments")
    p = [F(1,3)]*3
    assert agency(p,[F(1,3),F(1,2),F(1,6)]) == (F(1,2),F(1,2))
    assert agency(p,[F(1,6),F(1,3),F(1,2)]) == (F(1,2),0)
    assert agency(p,[F(2,3),F(1,12),F(1,4)]) == (F(3,4),F(1,2))
    grids = pooled = excluded = 0
    for n in range(1,6):
        for t in combinations(range(1,7),n):
            for m in product((1,2,4),repeat=n):
                x, *_ = menus(t,m)
                grids += 1
                pooled += int(any(a == b > 0 for a,b in zip(x,x[1:])))
                excluded += int(x[0] == 0)
    print(f"PASS screening | {grids} grids | {pooled} positive pools | {excluded} with exclusion")
    x,u,v,gap = menus((5,6,9),(2,1,F(3,2)))
    assert (x,u,v) == ([3,3,9],[0,3,12],F(297,4))
    assert gap([2,4,8],1) == (F(9,4),0,3,F(9,2))
    print("PASS worked menu | allocation 3,3,9 | rents 0,3,12 | profit 297/4 | loss 39/4")


def plot(name, points, xmax, ymax, xticks, yticks, colors, labels, guides, xlabel, ylabel):
    # All coordinates use exact ratios until final fixed-point formatting.
    def fmt(a):
        b = round(a*100000)
        return f"{b//100000}.{b%100000:05d}"
    def X(t): return fmt(12*F(t)/xmax)
    def Y(t): return fmt(F(9,2)*F(t)/ymax)
    out = [r'\begin{tikzpicture}[x=1cm,y=1cm,font=\small]']
    for t in yticks:
        out.append(rf'\draw[ink!13] (0,{Y(t)}) -- (12,{Y(t)});')
        out.append(rf'\node[left,ink] at (0,{Y(t)}) {{$ {t} $}};')
    for t,label in xticks:
        out.append(rf'\node[below,ink] at ({X(t)},0) {{$ {label} $}};')
    for t in guides:
        out.append(rf'\draw[ink!55,densely dashed] ({X(t)},0) -- ({X(t)},4.5);')
    out.append(r'\draw[ink] (0,4.5) -- (0,0) -- (12,0);')
    out.append(rf'\node[anchor=west,ink] at (0,4.88) {{{ylabel}}};')
    out.append(rf'\node[anchor=east,ink] at (12,-0.76) {{{xlabel}}};')
    for i,style in enumerate(colors):
        coords = ' '.join(f'({X(p[0])},{Y(p[i+1])})' for p in points)
        out.append(rf'\draw[{style},line join=round] plot coordinates {{{coords}}};')
    for x,y,color,label in labels:
        out.append(rf'\node[{color},fill=white,inner sep=2pt] at ({x},{y}) {{{label}}};')
    out.append(r'\end{tikzpicture}')
    (HERE/name).write_text('\n'.join(out)+'\n',encoding='utf-8')


def figures():
    points = []
    for k in range(12,57):
        t = F(k,96)
        g,h = agency([F(1,3)]*3,[F(1,3)+t,F(1,12),F(7,12)-t])
        assert g == max(F(3,4),3*t-F(3,4)) and h == max(3*t/2,3*t-F(3,4))
        points.append((t,1/h,1/g))
    styles = ['clay,line width=2pt','sea,line width=1.2pt,densely dashed']
    plot('wages.tex',points,F(7,12),6,[(F(1,8),'1/8'),(F(1,4),'1/4'),(F(1,3),'1/3'),
        (F(1,2),'1/2'),(F(7,12),'7/12')],range(7),styles,[(5.4,2.65,'clay','Nondecreasing wages'),
        (6.4,0.62,'sea','Unrestricted')],[F(1,2)],'Signal parameter $t$','Minimum expected wage')
    points = []
    for k in range(1,81):
        b = F(k,20)
        x,*_ = menus((5,6,9),(2,1,b))
        assert x[:2] == ([F(9,2)-b/2,6-3*b] if b < F(3,5) else [max(0,5-4*b/3)]*2)
        points.append((b,x[1],x[0]))
    plot('quality.tex',points,4,6,[(F(3,5),'3/5'),(1,'1'),(2,'2'),(3,'3'),(F(15,4),'15/4')],
        range(7),styles,[(0.88,2.87,'sea','$x_0$'),(1.29,4.20,'clay','$x_1$'),
        (6.6,2.29,'ink','Common quality'),(11.22,1.25,'ink','Exclusion')],
        [F(3,5),F(15,4)],'Top mass $k$','Optimal quality of the lower two types')
    print("PASS figures | 45 wage points | 80 menu points | exact knots included")


if __name__ == '__main__':
    checks()
    figures()
