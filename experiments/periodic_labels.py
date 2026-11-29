import sys
from z3 import And, Bool, If, Implies, Int, Or, Solver, Sum, sat
for period in map(int, sys.argv[1:]):
    bound = period
    live = [Bool(f"s_{i}") for i in range(period)]
    height = [Int(f"u_{i}") for i in range(period)]
    g = [2*height[i] + i%2 for i in range(period)]
    solver = Solver()
    solver.set(timeout=12000)
    for i in range(period):
        solver.add(height[i]>=-bound,height[i]<=bound)
    solver.add(live[0],height[0]==0,Sum([If(b,1,0) for b in live])>=13*period//22+1)
    for y in range(period):
        for d in range(1,period//2+1):
            x,z=(y-d)%period,(y+d)%period
            solver.add(Implies(And(live[x],live[y],live[z]),g[x]+g[z]==2*g[y]))
    outcome=solver.check()
    print(period,outcome,flush=True)
    if outcome==sat:
        model=solver.model()
        a=[(i,model.eval(g[i]).as_long()) for i in range(period) if bool(model.eval(live[i]))]
        groups={}
        for i,u in a: groups.setdefault((i+u)%period,[]).append(u)
        print(a,groups,flush=True)
