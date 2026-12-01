"""Candidate exact outcome for every two-token board, using sorted residuals."""
from itertools import combinations_with_replacement
from functools import cache

def concentrated(x,a,b,d):
    return d<=x or (d>=x+2 and d>b and b-a<=x and (a+b<=x or (x+a+b)%2==0))

def separate(x,y,a,b):
    return (a==b and a>y) or (x==y and b<=x) or (b>=y+2 and a>=y-x and ((a+x+y)%2==0 or a>=x+y+2))

def pred(k,qz):
    a=[z%(k+1) for z in qz if z>=k+1];p=[z for z in qz if z<k+1];a.sort();p.sort();q=sum(z//(k+1) for z in qz)
    if q==0:return True
    if q==1:return a[0]<min(p)
    if q==2:
        return concentrated(*a,*p) if len(a)==1 else separate(*a,*p)
    raise ValueError(qz)

def check(k):
    n=0
    for q, nact in [(1,1),(2,1),(2,2)]:
        for a in combinations_with_replacement(range(k+1),nact):
            for b in combinations_with_replacement(range(k+1),4-nact):
                c=[*b,*[x+(k+1)*(q+1-nact) for x in a]];n+=1
                legal=[]
                for i,x in enumerate(c):
                    if x<=k:continue
                    for j in range(4):
                        if i==j:continue
                        v=c[:];v[i]-=k+1;v[j]+=k;legal.append(pred(k,v))
                if pred(k,c)==any(legal):raise AssertionError((k,c,pred(k,c),legal))
    print(k,n,flush=True)
if __name__=='__main__':
    import sys
    for val in (map(int,sys.argv[1:]) if len(sys.argv)>1 else range(1,17)):check(val)
