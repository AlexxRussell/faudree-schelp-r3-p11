// Standalone verifier. No solver headers, solver library or generator code.
#include <algorithm>
#include <array>
#include <charconv>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using C = vector<int>;
static size_t lineno;
static void check(bool valid,const char *reason) {
    if(!valid) throw runtime_error(reason);
}

struct Fields {
    const char *p, *end;
    explicit Fields(const string &line) : p(line.data()+1), end(line.data()+line.size()) {}
    int next() {
        check(p<end && *p++==' ' && p<end,"expected field");
        int x;
        auto r=from_chars(p,end,x);
        check(r.ec==errc() && x>=-1000000000 && x<=1000000000,"integer");
        check((*p!='0' || r.ptr==p+1) && (*p!='-' || p[1]!='0'),"noncanonical integer");
        p=r.ptr;
        return x;
    }
    void done() {check(p==end,"unexpected suffix");}
};

struct Problem {
    int n=0,E=0,V=0,B=0,single=0;
    bool sat=false;
    vector<pair<int,int>> endpoint{{-1,-1}};
    vector<C> base;
    Problem(const string &name,const string &file) {
        ifstream f(file);
        check(bool(f>>n>>E>>V>>B>>single),"spec");
        // Host constants are independently specified here.
        const map<string,array<int,5>> forms={
            {"k14",{14,0,0,91,1}},{"k15",{15,0,0,105,0}},
            {"b10_10",{20,10,0,100,1}},{"b10_11",{21,10,0,110,0}},
            {"b9_12",{21,9,0,108,0}},{"b8_13",{21,8,0,104,1}},
            {"b8_13_6",{21,8,6,119,1}},{"b8_13_7",{21,8,7,125,0}}};
        int a=0,q=0;
        if(forms.contains(name)) {
            auto [order,left,extra,size,positive]=forms.at(name);
            check(n==order && E==size && V==E && single==0,"wrong host parameters");
            a=left;q=extra;sat=positive;
        } else {
            bool known=false;
            for(int t:{42,44}) for(int m:{0,6,7,8,9})
                known |= name=="h13_"+to_string(t)+"_"+to_string(m);
            check(known && single==1 && n==13 && E==78,"wrong core instance");
        }
        check(V>=E && V<10000 && B>0 && B<100000,"spec size");
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) {
            if(a && (j<a || (i>=a && j>=a+q))) continue;
            int x,y;
            check(bool(f>>x>>y) && i==x && j==y,"wrong host edge");
            endpoint.emplace_back(i,j);
        }
        check(int(endpoint.size())==E+1,"edge count");
        for(int i=0;i<B;i++) {
            C c;
            vector<bool> seen(V+1);
            int x;
            while(f>>x && x) {
                check(-V<=x && x<=V && !seen[abs(x)],"bad base literal");
                seen[abs(x)]=true;
                c.push_back(x);
            }
            check(f && !c.empty(),"bad base clause");
            base.push_back(std::move(c));
        }
        string extra;
        check(!(f>>extra) && f.eof(),"bad spec ending");
    }
    void graph_cut(char op,const C &cl) const {
        bool cycle=op=='c';
        check(!cycle || single,"cycle cut outside H13");
        check(cl.size()==10,"cut length");
        unsigned adj[21]{};
        int degree[21]{},start=-1;
        for(int x:cl) {
            check(abs(x)<=E && (x>0)==(cl.front()>0) && (!single || x<0),"cut polarity/host");
            auto [u,v]=endpoint[abs(x)];
            ++degree[u];++degree[v];
            adj[u]|=1u<<v;
            adj[v]|=1u<<u;
            start=u;
        }
        int ends=0,count=0;
        for(int v=0;v<n;v++) if(degree[v]) {
            check(degree[v]<=2,"branching cut");
            ++count;
            if(degree[v]==1) {++ends; start=v;}
        }
        check(ends==(cycle?0:2) && count==(cycle?10:11),"wrong pattern");
        // Reconstruct the whole walk. Ten distinct edge IDs are checked by
        // the clause parser. This excludes disconnected unions of cycles.
        int v=start;
        unsigned visited=0;
        for(int i=0;i<count;i++) {
            check(!(visited&(1u<<v)),"repeat");
            visited|=1u<<v;
            if(i+1<count) {
                int next=0;
                while(next<n && (!(adj[v]&(1u<<next)) || (visited&(1u<<next)))) ++next;
                check(next<n,"disconnected cut");
                v=next;
            }
        }
        if(cycle) check(adj[v]&(1u<<start),"open cycle");
    }
};

struct Entry {
    C clause;
    bool live;
};
struct Replay {
    const Problem &p;
    vector<Entry> db{{{},false}};
    vector<int> val,stamp;
    vector<C> originals;
    int empty=0,base=0,rup=0,del=0,paths[2]{},cycles=0;
    long long hints=0;
    explicit Replay(const Problem &problem) : p(problem),val(p.V+1),stamp(p.V+1) {}
    const C &active(int id) const {
        check(id>0 && id<int(db.size()) && db[id].live,"inactive or unknown id");
        return db[id].clause;
    }
    void derive(const C &cl,Fields &f) {
        fill(val.begin(),val.end(),0);
        for(int x:cl) val[abs(x)]=x>0?-1:1;
        bool conflict=false;
        for(int id;(id=f.next())!=0;) {
            check(!conflict,"hint after conflict");
            ++hints;
            int unit=0;
            for(int x:active(id)) {
                int a=x>0?val[x]:-val[-x];
                check(a!=1,"satisfied antecedent");
                if(!a) {
                    check(!unit,"nonunit antecedent");
                    unit=x;
                }
            }
            if(!unit) conflict=true;
            else val[abs(unit)]=unit>0?1:-1;
        }
        check(conflict,"missing RUP conflict");
        ++rup;
    }
    void event(char op,Fields &f) {
        int id=f.next();
        check(id>0 && (!empty || (op=='d' && id!=empty)),"bad id or event after contradiction");
        C cl;
        for(int x;(x=f.next())!=0;) {
            check(abs(x)<=p.V && stamp[abs(x)]!=int(lineno),"invalid or repeated variable");
            stamp[abs(x)]=int(lineno);
            cl.push_back(x);
            check(cl.size()<=size_t(p.V),"oversize");
        }
        if(op=='d') {
            C old=active(id);
            sort(cl.begin(),cl.end());sort(old.begin(),old.end());
            check(cl==old,"wrong deletion");
            db[id]={{},false};
            ++del;
        } else {
            check(id==int(db.size()),"nonconsecutive clause id");
            if(op=='r') {
                derive(cl,f);
                if(cl.empty()) empty=id;
            } else {
                if(op=='o') {
                    check(base<p.B && cl==p.base[base],"base mismatch");
                    ++base;
                } else {
                    check((op=='p' || op=='c') && base==p.B,"unknown operation or missing base");
                    p.graph_cut(op,cl);
                    if(op=='c') ++cycles;
                    else ++paths[cl[0]<0];
                }
                if(p.sat) originals.push_back(cl);
            }
            db.push_back({std::move(cl),true});
        }
        f.done();
    }
    void run(const string &name,const string &file) {
        ifstream in(file,ios::binary);
        string line,bits;
        lineno=1;
        check(getline(in,line) && line=="P11 1 "+name,"wrong certificate");
        bool terminal=false;
        while(getline(in,line)) {
            ++lineno;
            check(!in.eof() && !line.empty() && !terminal && lineno<50000000,"framing");
            Fields f(line);
            if(line[0]=='u') {
                check(!p.sat && empty && f.next()==empty && active(empty).empty(),"bad UNSAT");
                f.done();
                terminal=true;
            } else if(line[0]=='s') {
                check(p.sat && !empty && line.size()==size_t(2+p.E) && line[1]==' ',"bad SAT");
                bits=line.substr(2);
                check(bits.find_first_not_of("01")==string::npos,"bad bits");
                for(auto &cl:originals)
                    check(any_of(cl.begin(),cl.end(),[&](int x){
                        return (bits[abs(x)-1]=='1')==(x>0);
                    }),"model violates original");
                terminal=true;
            } else event(line[0],f);
        }
        check(in.eof() && !in.bad() && terminal && base==p.B,"missing evidence");
        cout<<"{\"status\":\""<<(p.sat?"SAT":"UNSAT")<<"\",\"edges\":"<<p.E<<",\"variables\":"<<p.V
            <<",\"base\":"<<base<<",\"paths_zero\":"<<paths[0]<<",\"paths_one\":"<<paths[1]
            <<",\"cycles\":"<<cycles<<",\"rup\":"<<rup<<",\"hints\":"<<hints
            <<",\"deletions\":"<<del<<",\"empty_id\":"<<empty<<",\"bits\":\""<<bits<<"\"}\n";
    }
};
int main(int argc,char **argv) {
    try {
        check(argc==4,"usage: replay NAME TRUSTED_INPUT CERTIFICATE");
        Problem p(argv[1],argv[2]);
        Replay(p).run(argv[1],argv[3]);
        return 0;
    } catch(const exception &e) {
        cerr<<"reject at line "<<lineno<<": "<<e.what()<<'\n';return 1;
    }
}
