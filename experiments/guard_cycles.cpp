#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>

using Bits = std::uint64_t;
struct Exit { unsigned zero, one; };
constexpr unsigned absent = ~0u;
bool add_one(Bits history, int d) {
    for (int step = 1; step <= d; ++step) {
        if (((history >> (step - 1)) & 1) && ((history >> (2 * step - 1)) & 1)) return false;
    }
    return true;
}
bool profile(int d) {
    std::vector<Bits> words{0};
    for (int j = 0; j < 2*d; ++j) {
        std::vector<Bits> next;
        for (auto w : words) {
            next.push_back(w << 1);
            if (add_one(w,d)) next.push_back((w << 1) + 1);
        }
        words.swap(next);
    }
    const Bits mask = (Bits(1) << (2*d)) - 1;
    std::unordered_map<Bits,unsigned> index;
    index.reserve(words.size());
    for (unsigned j=0; j<words.size(); ++j) index.emplace(words[j],j);
    std::vector<Exit> edges;
    for (auto w : words) {
        Bits zero = (w << 1) & mask;
        edges.push_back({index.at(zero),add_one(w,d) ? index.at(zero + 1) : absent});
    }
    index.clear();
    words.clear();
    std::vector<int> value(edges.size()), next(value);
    auto step = [&](const std::vector<int>& old, std::vector<int>& result) {
        for (unsigned j=0; j<edges.size(); ++j) {
            auto [z,o]=edges[j];
            result[j] = o==absent ? old[z] : std::max(old[z],1+old[o]);
        }
    };
    std::unordered_map<Bits,std::pair<int,int>> seen;
    for (int t=0; t<=2000; ++t) {
        int peak=value[0];
        Bits h=14695981039346656037ULL;
        for (int x : value) h = (h ^ unsigned(peak-x))*1099511628211ULL;
        if (auto it=seen.find(h); it!=seen.end()) {
            auto [p,oldpeak]=it->second;
            std::vector<int> prev(edges.size()), tmp(prev);
            for (int s=0; s<p; ++s) { step(prev,tmp); prev.swap(tmp); }
            int gain=peak-oldpeak;
            bool cert=true;
            for (unsigned j=0;j<prev.size();++j) if (prev[j]+gain!=value[j]) cert=false;
            if (cert) {
                int g=std::gcd(gain,t-p);
                if(d==12) {
                    auto den=(t-p)/g, num=gain/g;
                    std::vector<int> psi(edges.size()), a(edges.size()), b(a);
                    for(int j=0;j<t;++j) {
                        for(unsigned u=0;u<a.size();++u) psi[u]=std::max(psi[u],den*a[u]-num*j);
                        step(a,b); a.swap(b);
                    }
                    for(unsigned u=0;u<a.size();++u) {
                        auto [v,w]=edges[u];
                        if(psi[u]<psi[v]-num || (w!=absent && psi[u]<psi[w]+den-num)) std::abort();
                    }
                    std::vector<unsigned char> active(a.size()), moves;
                    std::vector<unsigned> stack, indexInStack(a.size());
                    bool success=false;
                    for(unsigned rt=0;rt<a.size()&&!success;++rt) {
                      if(active[rt]) continue;
                      stack={rt}; moves={0}; active[rt]=1; indexInStack[rt]=0;
                      while(!stack.empty()&&!success) {
                        auto u=stack.back(); auto& choice=moves.back();
                        if(choice==2) {active[u]=2;stack.pop_back();moves.pop_back();continue;}
                        int bit=choice++; auto v=bit?edges[u].one:edges[u].zero;
                        if(v==absent || psi[u]!=psi[v]+bit*den-num || active[v]==2) continue;
                        if(active[v]==1) {
                          std::cerr << "word ";
                          for(auto j=indexInStack[v];j<moves.size();++j) std::cerr<<int(moves[j]-1);
                          std::cerr<<"\n"; success=true; break;
                        }
                        indexInStack[v]=stack.size(); stack.push_back(v);moves.push_back(0);active[v]=1;
                      }
                    }
                }
                std::cout << d << " " << gain/g << "/" << (t-p)/g << " " << edges.size() << " " << p << " " << t-p << "\n" << std::flush;
                return true;
            }
        }
        seen[h]={t,peak};
        step(value,next);
        value.swap(next);
    }
    return false;
}
int main(int argc,char** argv) {
    int lim=argc>1?std::atoi(argv[1]):13;
    for(int d=1;d<=lim;++d) if(!profile(d)) return 1;
}
