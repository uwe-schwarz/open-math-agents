#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <vector>
using Mask = std::uint64_t;
struct Search {
    const int p;
    int best=0, minHoles=0, maxHoles=0, lowCost=0, maxLift=0;
    long long count=0;
    std::vector<std::vector<Mask>> bad;
    Mask full, representative=0;
    explicit Search(int p): p(p), bad(p,std::vector<Mask>(p)), full((Mask(1)<<p)-1) {
        for (int a=0; a<p; ++a) for (int d=1; d<p; ++d) {
            int y=(a+d)%p,z=(y+d)%p;
            if(a==z) continue;
            bad[a][y] |= bit(z); bad[y][a] |= bit(z);
            bad[a][z] |= bit(y); bad[z][a] |= bit(y);
            bad[y][z] |= bit(a); bad[z][y] |= bit(a);
        }
    }
    static Mask bit(int i) {return Mask(1)<<i;}
    Mask shift(Mask a,int t) const {return ((a<<t)&full)|(a>>(p-t));}
    int size(Mask a) const {return std::popcount(a);}
    void record(Mask a,int n) {
        Mask sums=0, mids=0;
        for (Mask z=a;z;z&=z-1) {
            int i=std::countr_zero(z); sums |= shift(a,i);
            for (Mask w=a ^ bit(i);w;w&=w-1) {
                int j=std::countr_zero(w);
                mids |= bit((((i+j)%p)*((p+1)/2))%p);
            }
        }
        int holes=p-size(sums), least=n;
        for(int t=1;t<p;++t) {
            Mask b=shift(a,t);
            Mask x=a & ~shift(mids,t),y=b & ~mids;
            int retained=size(x|y);
            least=std::min(least,2*n-retained);
        }
        if(n>best) {best=n;count=0;minHoles=p;maxHoles=0;lowCost=2*n;representative=a;}
        count++;
        minHoles=std::min(minHoles,holes); maxHoles=std::max(maxHoles,holes);
        if(least<lowCost) {lowCost=least; representative=a;}
    }
    void dfs(Mask a,Mask available,int n) {
        if(n+size(available)<best) return;
        if(!available) {if(n>=best) record(a,n);return;}
        while(available && n+size(available)>=best) {
            int i=std::countr_zero(available); available ^= bit(i);
            Mask next=available;
            for(Mask z=a;z;z&=z-1) next &= ~bad[i][std::countr_zero(z)];
            dfs(a|bit(i),next,n+1);
        }
    }
    void run() {
        Mask a=bit(0)|bit(1);
        dfs(a,full & ~a & ~bad[0][1],2);
        std::printf("p=%d cap=%d normalized_maxima=%lld holes=%d..%d minimum_loss=%d retained=%d\n",
                    p,best,count,minHoles,maxHoles,lowCost,2*best-lowCost);
        std::fflush(stdout);
    }
};
int main() {for (int p:{7,11,13,17,19,23,29,31,37,41,43,47,53}) Search(p).run();}
