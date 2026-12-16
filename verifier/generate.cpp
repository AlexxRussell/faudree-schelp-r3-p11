#include "search.hpp"
#include <cadical.hpp>
#include <tracer.hpp>
#include <charconv>
#include <cstdio>
#include <fstream>
#include <set>
#include <string>

using namespace std;
struct Log final: CaDiCaL::Tracer {
    FILE *out;
    char kind='o';
    Clause pending;
    int64_t original=0,derived=0,deleted=0,empty=0;
    int status=0;
    int64_t reported=0;
    explicit Log(FILE *f) : out(f) {}
    void number(int64_t x) {
        char b[32];
        b[0]=' ';
        auto p=to_chars(b+1,b+sizeof b,x);
        fwrite(b,1,p.ptr-b,out);
    }
    void line(char op,int64_t id,const Clause &cl) {
        fputc(op,out);
        number(id);
        for(int x:cl) number(x);
        number(0);
    }
    void add_original_clause(int64_t id,bool,const Clause &cl,bool restored) override {
        require(!restored && !pending.empty() && pending==cl,"original mismatch");
        pending.clear();
        ++original;
        line(kind,id,cl);
        fputc('\n',out);
    }
    void add_derived_clause(int64_t id,bool,int wit,const Clause &cl,const vector<int64_t> &h) override {
        require(wit==0 && !h.empty(),"unsupported inference");
        ++derived;
        line('r',id,cl);
        for(auto i:h) {
            require(i>0,"invalid antecedent");
            number(i);
        }
        fputs(" 0\n",out);
        if(cl.empty()) {
            require(!empty,"two empty clauses");
            empty=id;
        }
    }
    void delete_clause(int64_t id,bool,const Clause &cl) override {
        ++deleted;
        line('d',id,cl);
        fputc('\n',out);
    }
    void report_status(int s,int64_t id) override {status=s;reported=id;}
    void add_assumption(int) override {throw runtime_error("assumption");}
    void add_constraint(const Clause&) override {throw runtime_error("constraint");}
    void add_assumption_clause(int64_t,const Clause&,const vector<int64_t>&) override {throw runtime_error("assumption core");}
    void weaken_minus(int64_t,const Clause&) override {throw runtime_error("weaken");}
    void notify_equivalence(int,int) override {throw runtime_error("equivalence");}
    void conclude_unknown(const Clause&) override {throw runtime_error("unknown");}
    void submit(CaDiCaL::Solver &solver,char op,const Clause &cl) {
        kind=op;
        pending=cl;
        for(int x:cl) solver.add(x);
        solver.add(0);
        require(pending.empty(),"missing original event");
    }
};
int produce(const string& name,const string &input,const string &output) {
    ifstream spec(input);
    int n,edges,vars,base,single;
    require(bool(spec>>n>>edges>>vars>>base>>single),"instance header");
    vector<pair<int,int>> endpoints;
    int edge[21][21]={};
    require(n>0 && n<=21 && edges>0 && edges<=210 && vars>=edges && base>0,"ranges");
    for(int i=1;i<=edges;i++) {
        int u,v;
        require(bool(spec>>u>>v) && 0<=u && u<v && v<n && !edge[u][v],"edge");
        endpoints.emplace_back(u,v);
        edge[u][v]=edge[v][u]=i;
    }
    FILE *f=fopen(output.c_str(),"wb");
    require(f,"open");
    fprintf(f,"P11 1 %s\n",name.c_str());
    Log log(f);
    CaDiCaL::Solver solver;
    require(solver.configure("plain") && solver.set("quiet",1) && solver.set("seed",11),"solver setup");
    solver.connect_proof_tracer(&log,true,false);
    for(int i=1;i<=edges;i++) solver.freeze(i);
    for(int i=0;i<base;i++) {
        Clause cl;
        int a;
        while(spec>>a && a) cl.push_back(a);
        require(bool(spec) && !cl.empty(),"invalid base");
        log.submit(solver,'o',cl);
    }
    string extra;
    require(!(spec>>extra),"trailing instance");
    RNG rng;
    int rounds=0;
    for(;;) {
        ++rounds;
        int result=solver.solve();
        require(result==10 || result==20,"unknown");
        require(log.status==result,"missing or wrong status");
        if(result==20) {
            require(log.empty && log.reported==log.empty,"no empty conclusion");
            fprintf(f,"u %lld\n",(long long)log.empty);
            break;
        }
        require(!log.empty,"spurious contradiction");
        Graph colors[2]={Graph(n),Graph(n)};
        string bits;
        for(int i=1;i<=edges;i++) {
            int v=solver.val(i);
            require(v==i || v==-i,"model");
            bits.push_back(v>0?'1':'0');
            auto [a,b]=endpoints[i-1];
            colors[v>0].add(a,b);
        }
        set<pair<char,Clause>> batch;
        for(int c=single?1:0;c<2;c++) {
            for(int cycle=0;cycle<=single;cycle++) {
                colors[c].search(cycle,single?4:1,rng,[&](int *p) {
                    Clause cl;
                    for(int j=0;j<10;j++) {
                        int x=edge[p[j]][p[(j+1)%(cycle?10:11)]];
                        require(x && bits[x-1]==char('0'+c),"wrong model cut");
                        cl.push_back(c?-x:x);
                    }
                    sort(cl.begin(),cl.end());
                    batch.emplace(cycle?'c':'p',std::move(cl));
                },!single);
            }
        }
        if(batch.empty()) {
            fprintf(f,"s %s\n",bits.c_str());
            break;
        }
        for(auto &[op,cl]:batch) {
            log.submit(solver,op,cl);
            if(log.empty) break;
        }
    }
    auto conflicts=solver.get_statistic_value("conflicts");
    require(solver.disconnect_proof_tracer(&log),"tracer");
    require(!ferror(f) && !fclose(f),"write");
    cout<<"{\"solver\":\""<<CaDiCaL::Solver::version()<<"\",\"rounds\":"<<rounds
        <<",\"conflicts\":"<<conflicts<<",\"original\":"<<log.original<<",\"derived\":"<<log.derived<<",\"deleted\":"<<log.deleted<<"}\n";
    return 0;
}
int main(int argc,char **argv) {
    try {
        require(argc==4,"usage: generate NAME INSTANCE CERTIFICATE");
        return produce(argv[1],argv[2],argv[3]);
    } catch(const exception &e) {
        cerr<<"generation failed: "<<e.what()<<'\n';return 1;
    }
}
