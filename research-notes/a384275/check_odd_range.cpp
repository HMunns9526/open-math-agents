// Usage: c++ -O3 -std=c++17 check_odd_range.cpp -o check && ./check 1000000000 1400000000
// An optional third argument prints every term for comparison with the OEIS table.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

class Factors {
    static constexpr std::array<int,8> residues{1,7,11,13,17,19,23,29};
    static constexpr std::array<int,8> increments{6,4,2,4,2,4,6,2};
    std::array<int,30> slot{};
    std::vector<uint16_t> smallest;
public:
    explicit Factors(int limit) : smallest(8*(limit/30+1)) {
        for (int i=0; i<8; ++i) slot[residues[i]]=i;
        for (int p=7; int64_t(p)*p<=limit; ++p) {
            if (p%2==0 || p%3==0 || p%5==0 || smallest[key(p)]) continue;
            int ix=slot[p%30];
            for (int64_t v=int64_t(p)*p; v<=limit; ix=(ix+1)%8) {
                auto &f=smallest[key(int(v))];
                if (!f) f=static_cast<uint16_t>(p);
                v+=p*increments[ix];
            }
        }
    }
    int key(int v) const {return 8*(v/30)+slot[v%30];}
    template<class F> void each(int v,F visit) const {
        for (int p : {2,3,5}) {
            if (v%p) continue;
            visit(p);
            do {v/=p;} while (v%p==0);
        }
        while (v>1) {
            int p=smallest[key(v)];
            if (!p) {visit(v); break;}
            visit(p);
            do {v/=p;} while (v%p==0);
        }
    }
};

int main(int argc,char **argv) {
    if (argc<3 || argc>4) return 2;
    const int count=std::stoi(argv[1]), limit=std::stoi(argv[2]);
    if (count<3 || limit<count || limit>1500000000) return 2;
    const bool emit=argc==4;
    Factors factors(limit);
    std::vector<bool> used(limit+1);
    std::vector<bool> old(3+8*(limit/30+1));
    auto prime_key=[&](int p){return p==2?0:p==3?1:p==5?2:3+factors.key(p);};
    std::vector<int> cursor(3+8*(limit/30/32+1));
    used[1]=used[2]=used[4]=old[0]=true;
    int previous=4, largest=4;
    int64_t smallest_gap=std::numeric_limits<int64_t>::max();
    int nearest_index=0,nearest_value=0;
    if (emit) std::cout<<"1 1\n2 2\n3 4\n";
    for (int n=4;n<=count;++n) {
        int best=limit+1;
        factors.each(previous,[&](int p) {
            const int index=prime_key(p);
            int64_t v=index<int(cursor.size()) && cursor[index] ? cursor[index] : p;
            while (v<best && used[v]) v+=p;
            if (index<int(cursor.size()) && v<=limit) cursor[index]=int(v);
            if (!old[index]) {
                while (v<best) {
                    bool ok=false;
                    if (!used[v]) factors.each(int(v),[&](int q){if(old[prime_key(q)]) ok=true;});
                    if (ok) break;
                    v+=p;
                }
            }
            if (v<best) best=int(v);
        });
        if (best>limit) throw std::runtime_error("term exceeded allocated search range");
        if (emit) std::cout<<n<<" "<<best<<"\n";
        if (best==n) std::cerr<<"fixed "<<n<<"\n";
        if (n>100000000 && n%2==1) {
            const int64_t gap=std::abs(int64_t(n)-best);
            if (gap<smallest_gap) {smallest_gap=gap; nearest_index=n; nearest_value=best;}
        }
        factors.each(previous,[&](int p){old[prime_key(p)]=true;});
        used[best]=true; previous=best; largest=std::max(best,largest);
    }
    std::cerr<<"completed "<<count<<" last "<<previous<<" maximum "<<largest<<"\n";
    if(nearest_index) std::cerr<<"closest odd index beyond 100 million "<<nearest_index
                              <<" value "<<nearest_value<<" gap "<<smallest_gap<<"\n";
}
