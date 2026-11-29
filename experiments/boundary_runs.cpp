#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::uint64_t;
int count(Mask v) { return std::popcount(v); }
struct Exit { Mask run; int output; };

struct Search {
    int n, k, target = 0, best = 0, min_exits = 1000000;
    Mask witness = 0;
    std::vector<Mask> rows;
    std::vector<Exit> extensions;
    Search(int width, int length) : n(width), k(length) {
        int m = (k+1)/2;
        for (int x=0; x<n; ++x) {
            for (int d=1; x+(m-1)*d<n; ++d) {
                Mask run = 0;
                for (int j=0; j<m; ++j) run |= Mask(1)<<(x+j*d);
                if (x+m*d>=n) extensions.push_back({run, x+m*d-n});
                if (x+(k-1)*d>=n) continue;
                for (int j=m; j<k; ++j) run |= Mask(1)<<(x+j*d);
                rows.push_back(run);
            }
        }
    }
    Mask exit_mask(Mask used) const {
        Mask marked = 0;
        for (auto [run, output] : extensions)
            if ((used & run)==run) marked |= Mask(1)<<output;
        return marked;
    }
    void visit(Mask used, Mask open) {
        int got = count(used);
        if (target && min_exits==0) return;
        if (target ? got+count(open)<target : got+count(open)<=best) return;
        if (!target && got>best) { best=got; witness=used; }
        if (target && got==target) {
            int e=count(exit_mask(used));
            if (e<min_exits) { min_exits=e; witness=used; }
            return;
        }
        if (target && count(exit_mask(used))>=min_exits) return;
        Mask available = used|open;
        std::array<int,64> scores{};
        std::array<std::vector<Mask>,9> constraints;
        for (Mask row : rows) {
            if (row & ~available) continue;
            Mask rest = row & open;
            if (!rest) return;
            if (std::has_single_bit(rest)) { open &= ~rest; available &= ~rest; }
            else constraints[count(rest)].push_back(rest);
        }
        int allowed=got+count(open);
        Mask packed=0;
        int floor=target ? target : best+1;
        for (int len=2; len<=k; ++len) for (Mask edge:constraints[len]) {
            if (edge & ~open) continue;
            if (!(packed & edge)) {
                packed |= edge;
                if (--allowed<floor) return;
            }
            for (Mask u=edge; u; u&=u-1) scores[std::countr_zero(u)] += 1<<(k-len);
        }
        if (got+count(open)<floor || !open) return;
        int pivot=std::countr_zero(open);
        for (Mask u=open; u; u&=u-1) {
            int pos=std::countr_zero(u);
            if (scores[pos]>scores[pivot]) pivot=pos;
        }
        Mask bit=Mask(1)<<pivot;
        visit(used|bit,open^bit);
        visit(used,open^bit);
    }
    void run() {
        Mask full=(Mask(1)<<n)-1;
        visit(0,full);
        std::cout << n << " " << k << " " << best;
        for (int t=best; t>=best-2 && t>0; --t) {
            target=t; min_exits=n+1;
            visit(0,full);
            std::cout << " " << min_exits;
        }
        std::cout << std::endl;
    }
};
int main(int argc, char **argv) {
    if (argc!=3) return 1;
    const int k=std::stoi(argv[1]), n=std::stoi(argv[2]);
    if (k<3 || k>8 || n<3 || n>62) return 1;
    Search(n,k).run();
}
