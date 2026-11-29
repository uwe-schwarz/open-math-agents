from collections import deque
from itertools import product
def maximum(rows):
 n=len(rows); right=[-1]*n; left=[-1]*n
 while True:
  distance=[-1]*n; queue=deque()
  for x in range(n):
   if left[x]<0: queue.append(x); distance[x]=0
  while queue:
   u=queue.popleft()
   for v in rows[u]:
    w=right[v]
    if w>=0 and distance[w]<0: distance[w]=distance[u]+1; queue.append(w)
  def add(x):
   for v in rows[x]:
    w=right[v]
    if w<0 or (distance[w]==distance[x]+1 and add(w)):
     left[x]=v; right[v]=x; return True
   distance[x]=-1; return False
  if not any([add(x) for x in range(n) if left[x]<0]): break
 return sum(i>=0 for i in left)
for j in range(2,9):
 S=sorted(sum(x*3**i for i,x in enumerate(w)) for w in product(range(2),repeat=j))
 B=[x for x in S if x%2==0]; C={x for x in S if x%2}
 hist=[]
 from random import Random
 qvals=list(range(1,S[-1]+1,2))
 if len(qvals)>321:qvals=Random(j).sample(qvals,321)
 for q in qvals:
  if q%3==0:continue
  rows=[[i for i,v in enumerate(B) if 2*u-v-q in C or 2*v-u+q in C] for u in B]
  hist.append((maximum(rows),q))
 print(j,len(B),min(hist),max(hist),[q for v,q in hist if v==min(hist)[0]][:9],flush=True)
