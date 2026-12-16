#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Clause = std::vector<int>;
inline void require(bool ok, const char *why) {
    if (!ok) throw std::runtime_error(why);
}

struct RNG {
    uint32_t x = 110021;
    uint32_t next() {
        x ^= x << 13;
        x ^= x >> 17;
        return x ^= x << 5;
    }
};
struct Graph {
    int n;
    uint32_t adj[21]{};
    explicit Graph(int n) : n(n) { require(n>=1 && n<=21,"order"); }
    void add(int a, int b) {
        adj[a] |= 1u << b;
        adj[b] |= 1u << a;
    }
    // A nonzero shift rotates each neighbour scan. The search is exhaustive
    // unless it returns the requested number of witnesses.
    template <class Emit>
    void walk(int depth, uint32_t used, bool cycle, int shift,
              int &remaining, int *vertices, Emit &emit) const {
        if (depth==(cycle ? 10 : 11)) {
            if (!cycle || (adj[vertices[9]] & (1u<<vertices[0]))) {
                emit(vertices);
                --remaining;
            }
            return;
        }
        uint32_t choices=adj[vertices[depth-1]] & ~used;
        if(cycle && depth==9) choices &= adj[vertices[0]];
        while(choices && remaining) {
            int v=shift<0?std::countr_zero(choices):((std::countr_zero(std::rotr(choices,shift))+shift)&31);
            choices &= ~(1u<<v);
            vertices[depth]=v;
            walk(depth+1,used|(1u<<v),cycle,shift<0?-1:(shift+7)&31,remaining,vertices,emit);
        }
    }
    template <class Emit>
    int search(bool cycle, int per_root, RNG &rng, Emit emit, bool canonical=false) const {
        if (n<(cycle?10:11)) return 0;
        int count=0, path[11];
        for(int v=0;v<n;++v) {
            int k=per_root;
            path[0]=v;
            walk(1,1u<<v,cycle,canonical?-1:int(rng.next()%n),k,path,emit);
            count+=per_root-k;
        }
        return count;
    }
    bool has(bool cycle) const {
        RNG rng;
        return search(cycle,1,rng,[](int*){})!=0;
    }
};

// Independent exhaustive subset search. For a fixed first vertex, reach[S]
// is the set of possible last vertices of a simple path using exactly S.
inline bool subset_test(const Graph &g,bool cycle) {
    unsigned end=1u<<g.n;
    std::vector<unsigned> reach(end);
    int target=cycle?10:11;
    for(int first=0;first<g.n;++first) {
        std::fill(reach.begin(),reach.end(),0);
        reach[1u<<first]=1u<<first;
        for(unsigned s=1;s<end;++s) if(reach[s]) {
            if(std::popcount(s)==target) {
                if(!cycle || (reach[s]&g.adj[first])) return true;
                continue;
            }
            for(unsigned q=reach[s];q;q&=q-1) {
                int u=std::countr_zero(q);
                for(unsigned v=0;v<unsigned(g.n);++v) {
                    unsigned bit=1u<<v;
                    if(!(s&bit) && (g.adj[u]&bit)) reach[s|bit]|=bit;
                }
            }
        }
    }
    return false;
}
inline void self_test() {
    Graph k[3]={Graph(20),Graph(20),Graph(20)};
    auto color=[](int u,int v) {
        if(u/10==v/10) return 0;
        return 1+((u/5^v/5)&1);
    };
    int counts[3]={};
    for(int i=0;i<20;i++) for(int j=0;j<i;j++) {
        int c=color(i,j);
        require(c==color(j,i),"asymmetry");
        k[c].add(i,j);
        ++counts[c];
    }
    for(int c=0;c<3;c++) {
        require(counts[c]==(c?50:90),"K20 count");
        unsigned left=(1u<<20)-1;
        for(int i=0;i<2;i++) {
            require(left!=0,"K20 connected");
            unsigned todo=left&-left, seen=0;
            while(todo) {
                int v=std::countr_zero(todo);
                seen |= 1u<<v;
                todo=(todo|k[c].adj[v])&~seen;
            }
            require(std::popcount(seen)==10,"K20 component");
            left &= ~seen;
        }
        require(!left && !k[c].has(false),"K20 witness");
    }
    RNG rng;
    for(int i=0;i<600;i++) {
        Graph g(10+rng.next()%4);
        int probability=15+rng.next()%46;
        for(int u=0;u<g.n;u++) for(int v=0;v<u;v++)
            if(int(rng.next()%100)<probability) g.add(u,v);
        for(bool cycle:{false,true})
            require(g.has(cycle)==subset_test(g,cycle),"random differential");
    }
    for(int i=0;i<8;i++) {
        Graph g(12);
        for(int v=0;v<9;v++) g.add(v,v+1);
        if(i&1) g.add(0,9);
        if(i&2) g.add(9,10);
        if(i&4) g.add(0,11);
        for(bool cycle:{false,true})
            require(g.has(cycle)==(cycle ? bool(i&1) : bool(i&6)) &&
                    g.has(cycle)==subset_test(g,cycle),"adversarial differential");
    }
    std::cout << R"({"k20":true,"seed":110021,"random":600,"controls":8,"comparisons":1216})" << '\n';
}
