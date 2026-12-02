// Independent direct game enumeration; no quotient transition code is used in the game.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
using Four=std::array<int,4>;
using std::next_permutation;
#include "trees.hpp"
static uint32_t key(Four a) {
    assert(a[0]>=0 && a[3]<=255);
    return (((uint32_t(a[0])*256+a[1])*256+a[2])*256+a[3]);
}
static bool paired(const Four& b) {return b[0]==b[1] && b[2]==b[3];}
static bool predicts(Four b,int k,int rank) {
    const int step=k+1;
    std::array<std::pair<int,int>,4> rq;
    for(int j=0;j<4;j++)rq[j]={b[j]%step,b[j]/step};
    std::sort(rq.begin(),rq.end());
    Four r,q;int code=0;
    for(int i=0;i<4;i++){r[i]=rq[i].first;q[i]=rq[i].second;code+=q[i]<<(3*i);}
    if(rank==2){
        Four active{},passive{};int n=0,u=0;
        for(int i=0;i<4;i++)if(q[i])active[n++]=r[i];else passive[u++]=r[i];
        if(n==1){auto [a,c,d,ignore]=passive;int x=active[0];
            return d<=x || (x+2<=d && c<d && c<=x+a && (a+c<=x || (x+a+c)%2==0));}
        int x=active[0],y=active[1],a=passive[0],c=passive[1];
        return (a==c && y<a) || (x==y && c<=x) || (y+2<=c && y<=a+x && ((a+x+y)%2==0 || x+y+2<=a));
    }
    if(rank==3 || rank==4)return tree(code,k,r);
    if(rank==6 && paired(b))return true;
    // Iterate every relabeling of the four piles independently of the sorted tree rows.
    do {
        Four q,r;for(int j=0;j<4;j++){q[j]=b[j]/step;r[j]=b[j]%step;}
        int a=r[0],c=r[1],d=r[2],e=r[3];
        if(rank==5 && q==Four{0,0,0,5} &&
             ((a==0 && c==0 && (d==0 || (e<=d && d!=e+2) || (d==1 && e==k))) ||
              (a==0 && c==1 && d==1 && e==2) || (a==1 && c==1 && d==1 && (e==3 || e==k))))return true;
        if(rank==5 && q==Four{0,1,1,3} && c==0 && d==0 && ((a==0 && e>=1) || (a==1 && e==k)))return true;
        if(rank==6 && (q==Four{0,1,1,4} || q==Four{1,1,1,3}) && a+c+d+e==0)return true;
        if(rank==6 && q==Four{0,0,1,5} && a==1 && c==1 && d==0 && e==0)return true;
    } while(next_permutation(b.begin(),b.end()));
    return false;
}
static bool allowed(Four b,int k) {
    if(paired(b))return true;
    do {
        auto [a,c,d,e]=b;
        if(a==c && c==d && a<=k && e==a+4*k+2)return true;
        if(b==Four{0,0,k-2,6*k+3} || b==Four{0,0,k,6*k+1} || b==Four{1,k,3*k,3*k})return true;
        if(a+c==k-1 && d==3*k+1 && e==3*k+1)return true;
        if(a==k-1 && c==k && d>=k && d<=k+2 && e==4*k+2-(d-k))return true;
        if(a==k && c==k && d>=k && 2*d<=3*k-1 && e==5*k+1-d)return true;
    }while(next_permutation(b.begin(),b.end()));
    return false;
}
int main(int argc,char**argv){
    const int limit=argc>1?std::atoi(argv[1]):23;
    for(int k=9;k<=limit;k+=2){
        std::unordered_map<uint32_t,bool> last,cur;
        std::array<long long,7> compared{},losses{};long long total=0,boundary=0;
        for(int n=0;n<=7*k+3;n++){
            cur.clear();
            for(int a=0;4*a<=n;a++)for(int c=a;a+3*c<=n;c++)for(int d=c;a+c+2*d<=n;d++){
                Four p{a,c,d,n-a-c-d};bool win=false;
                for(int i=0;i<4 && !win;i++)if(p[i]>=k+1)for(int j=0;j<4 && !win;j++)if(j!=i){
                    Four v=p;v[i]-=k+1;v[j]+=k;std::sort(v.begin(),v.end());
                    win=!last.at(key(v));
                }
                cur.emplace(key(p),win);total++;
                int rank=0;for(int z:p)rank+=z/(k+1);
                if(rank>=2 && rank<=6 && (rank<=3 || (n<=7*k+1 && n%2==0))){
                    bool pred=predicts(p,k,rank);compared[rank]++;losses[rank]+=!win;
                    if(pred==win){std::cerr<<"MISMATCH "<<k<<' '<<n<<' '<<a<<' '<<c<<' '<<d<<' '<<p[3]<<'\n';return 1;}
                }
                if(n==7*k+1 && !win){boundary++;if(!allowed(p,k)){std::cerr<<"bad endpoint\n";return 2;}}
            }
            std::swap(last,cur);
        }
        std::cout<<"k="<<k<<" all="<<total<<" H3_loss="<<boundary<<" tested/lost";
        for(int q=2;q<=6;q++)std::cout<<" Q"<<q<<'='<<compared[q]<<'/'<<losses[q];
        std::cout<<std::endl;
    }
}
