from pysat.formula import CNF
from pysat.solvers import Cadical195, Glucose4
import itertools
n=6; k=3; b=5
def add(*xs):
    # vectors in Z6^4
    return tuple(sum(x[t] for x in xs)%n for t in range(4))
def scal(a,x): return tuple((a*x[t])%n for t in range(4))
def v(*x): return tuple(a%n for a in x)
e1=v(1,0,0,0); e2=v(0,1,0,0); e3=v(0,0,1,0); f=v(0,0,0,1)
z=v(1,1,1,4)
W=[z]+[f]*3
for e in (e1,e2,e3):
    W += [e]*2 + [add(e,f)]*3
assert len(W)==19
# 15 coords: block i coords 4i..4i+3, F1=12, F2=13, u=14
def embed4(i, g):
    out=[0]*15
    for t in range(4): out[4*i+t]=g[t]%n
    return tuple(out)
S=[]
for i in range(3):
    for g in W: S.append(embed4(i,g))
# F_i^4 for i=0,1
for j in range(2):
    for _ in range(4):
        out=[0]*15; out[12+j]=1; S.append(tuple(out))
# center
c=[0]*15
c[14]=1
for i in range(3):
    c[4*i+3]=(-1)%n
for j in range(2):
    c[12+j]=(-1)%n
S.append(tuple(c))
# c,a,d for each block
s=(-1)%n
cvec=embed4(0, scal(s,f))  # c_i = -f_i
# a_i, d_i
a=[embed4(i, add(e2, scal(-1,e1), scal(s,f))) for i in range(3)]
d=[embed4(i, add(e3, scal(-1,e2), scal(s,f))) for i in range(3)]
for i in range(2):
    for g,coef in [(a[i],3),(d[i],3)]:
        t=list(g); t[14]=1; t[12+i]=(t[12+i]+coef)%n; S.append(tuple(t))
    for _ in range(2):
        t=[0]*15; t[14]=1; t[12+i]=2; S.append(tuple(t))
for i in [2]:
    for g in (a[i],d[i]):
        t=list(g); t[14]=1; S.append(tuple(t))
print('len S',len(S))
assert len(S)==76
# SAT encoding per coordinate
cnf=CNF()
# x vars 1..76
xvars=list(range(1,77))
# state vars: base 100, for t=0..76, r=0..5
def st(t,r): return 100 + t*6 + r
# exactly-one states for each t
for t in range(77):
    vals=[st(t,r) for r in range(6)]
    cnf.append(vals)  # at least one
    for a1,a2 in itertools.combinations(vals,2):
        cnf.append([-a1,-a2])
# initial state 0
for r in range(6):
    cnf.append([st(0,r)] if r==0 else [-st(0,r)])
# transitions
for t,g in enumerate(S):
    x=xvars[t]
    for r in range(6):
        cur=st(t,r)
        a=g
        # compute next residue vector g sum? states per coordinate separately; do per coordinate below
        pass
# For each coordinate, we need separate state layers; current st is global; redo with per-coordinate states
cnf=CNF()
xvars=list(range(1,77))
# state var base 1000 + coord*1000 + t*6 + r
def st(c,t,r): return 1000 + c*1000 + t*6 + r
for c in range(15):
    for t in range(77):
        vals=[st(c,t,r) for r in range(6)]
        cnf.append(vals)
        for a1,a2 in itertools.combinations(vals,2): cnf.append([-a1,-a2])
    for r in range(6):
        cnf.append([st(c,0,r)] if r==0 else [-st(c,0,r)])
# add nonempty clause
cnf.append(xvars)
for c in range(15):
    for t,g in enumerate(S):
        x=xvars[t]; a=g[c]%6
        for r in range(6):
            cur=st(c,t,r)
            nxt0=st(c,t+1,r)
            nxt1=st(c,t+1,(r+a)%6)
            # x & cur -> nxt1
            cnf.append([-x,-cur,nxt1])
            # not x & cur -> nxt0
            cnf.append([x,-cur,nxt0])
    # final state 0
    cnf.append([st(c,76,0)])
print('vars',cnf.nv,'clauses',len(cnf.clauses))
for name, Solver in (('Cadical195', Cadical195), ('Glucose4', Glucose4)):
    print(f'{name}: solving...')
    solver = Solver(bootstrap_with=cnf.clauses)
    res = solver.solve()
    print(f'{name}: result', res)
    if res:
        model = solver.get_model()
        true_x = [i+1 for i in range(76) if model[i] > 0]
        print('subset len', len(true_x), true_x[:20])
        # verify the returned subset really has zero sum
        total = [0]*15
        for i in true_x:
            for c in range(15):
                total[c] = (total[c] + S[i][c]) % 6
        print('sum', total)
    solver.delete()

