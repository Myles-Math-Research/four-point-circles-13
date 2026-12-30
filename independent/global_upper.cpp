// SPDX-License-Identifier: MIT
// Read 12-point affine orientation tables. Entry 'chi[i][j][k]' equals the
// determinant sign after putting the chosen (13th) point first.
#include <array>
#include <bitset>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <vector>
#include <fstream>
using namespace std;
struct Config {
    int type;
    signed char chi[12][12][12]{};
    int d(int x,int y,int z) const { return chi[x][y][z]; }
};
vector<Config> A;
struct Root {
    int id,p,sign;
    array<int,11> order;
    array<int,12> code{};
    array<int,11> key;
    int ang(int i,int j) const { return sign*A[id].d(p,i,j); }
    int ori(int i,int j,int k) const { return sign*A[id].d(i,j,k); }
    Root(int id,int p,int sign): id(id),p(p),sign(sign) {
        int n=0;
        for (int i=0;i<12;i++) if(i!=p){
            int pos=0,neg=0;
            for(int j=0;j<12;j++) if(j!=p && j!=i) {
                int a=ang(i,j); pos+=a>0;neg+=a<0;
            }
            code[i]=pos*11+neg;
            order[n++]=i;
        }
        stable_sort(order.begin(),order.end(),[&](int i,int j){return code[i]<code[j];});
        for (int i=0;i<11;i++) key[i]=code[order[i]];
        map<int,int> multiplicity;
        for(int i:order) multiplicity[code[i]]++;
        stable_sort(order.begin(), order.end(), [&](int i,int j){return multiplicity[code[i]]<multiplicity[code[j]];});
    }
};
// For a source at a, target at b, p in source represents b, q in target
// represents a. Require the target's actual signs to be the NEGATIVES of
// its stored signs. This gives ang equality and the following five signs.
using Mask = bitset<330>;
Mask adj[330];
long long calls = 0;

// adj[i] is the CLOSED neighborhood in the graph of conflicts.
// A family can use at most one member of each clique.
bool pack(Mask m,int need) {
    calls++;
    if(need<=0) return true;
    if((int)m.count()<need) return false;
    int cap=0;
    for(Mask a=m;a.any() && cap<need;cap++){
        Mask cl=a;
        while(cl.any()){
            int i=cl._Find_first();
            a.reset(i);
            cl.reset(i);
            cl&=adj[i];
        }
    }
    if(cap<need) return false;
    int best=-1,high=0;
    for(int i=m._Find_first();i<330;i=m._Find_next(i)){
        int d=(adj[i]&m).count();
        if(d>high){high=d;best=i;}
    }
    if(high==1) return true;
    if(pack(m&~adj[best],need-1))return true;
    m.reset(best);
    return pack(m,need);
}

int degree(int i){return A[i].type;}
long long passes=0,tested=0,alive=0;
using Perm=array<int,12>;
map<pair<int,int>,long long> byDegree;
map<int,long long> candidateCounts;
int threshold=56;
#ifdef GLOBAL_PACK_DUMP
ofstream raw;
#endif
bool packable(const Root &r,const Root &s,const Perm &f){
    const auto &V=r.order;
    int common=0;
    for(int u:V){
        int zeros=0;
        for(int v:V)if(u!=v&&r.ang(u,v)==0) zeros++;
        common+=zeros==1;
    }
    assert(common%2==0);
    int need=threshold-degree(r.id)-degree(s.id)+common/2;
    vector<unsigned> blocks;
    for(int a:V) for(int b:V)if(a<b)
    for(int c:V)if(b<c) for(int d:V)if(c<d){
        auto h=[&](int x,int y,int z){return r.ori(x,y,z);};
        auto g=[&](int x,int y,int z){return s.ori(f[x],f[y],f[z]);};
        int u=h(a,b,c),v=h(a,b,d),w=h(a,c,d),z=h(b,c,d);
        if(!u||!v||!w||!z||u-v+w-z)continue;
        int t=u*g(a,b,c);
        if(!t||v*g(a,b,d)!=t||w*g(a,c,d)!=t||z*g(b,c,d)!=t)continue;
        blocks.push_back((1<<a)|(1<<b)|(1<<c)|(1<<d));
    }
#ifdef GLOBAL_PACK_DUMP
    raw<<need-1;
    for(unsigned q:blocks)raw<<" "<<q;
    raw<<"\n";
#endif
    int n=blocks.size();
    candidateCounts[n]++;
    Mask mask;
    for(int i=0;i<n;i++){
        mask.set(i);
        adj[i].reset();
        for(int j=0;j<n;j++)if(__builtin_popcount(blocks[i]&blocks[j])>=3)adj[i].set(j);
    }
    return pack(mask,need);
}
void extend(const Root &r,const Root &s, int k, int taken, Perm &f) {
    if(k==11) {
        passes++;
        byDegree[{degree(r.id),degree(s.id)}]++;
        if(packable(r,s,f))alive++;
        return;
    }
    int i=r.order[k];
    for(int j:s.order) {
        if((taken>>j&1)||r.code[i]!=s.code[j]) continue;
        bool ok=true;
        for(int u=0;u<k && ok;u++){
            int x=r.order[u];
            if(r.ang(x,i)!=s.ang(f[x],j)) { ok=false;break; }
            for(int v=0;v<u;v++){
                int y=r.order[v];
                int pos=0,neg=0;
                for(int a:{-s.ori(f[x],f[y],j),-r.ori(x,y,i),r.ang(y,i),-r.ang(x,i),r.ang(x,y)}) {
                    pos+=a>0;neg+=a<0;
                }
                if((pos+neg>0)&&(pos<2 || neg<2)) { ok=false;break; }
            }
        }
        if(ok){
            f[i]=j;
            extend(r,s,k+1,taken|(1<<j),f);
        }
    }
}
int main(int argc,char** argv){
#ifdef GLOBAL_PACK_DUMP
    if(argc!=4) return 1;
    raw.open(argv[3]);assert(raw);
#else
    if(argc!=3) return 1;
#endif
    ifstream in(argv[1]);threshold=stoi(argv[2]);
    assert(in);
    int ti,id;string w;
    while(in>>ti>>id>>w) {
        assert(ti==18||ti==19);
        assert(w.size()==220);
        Config z;z.type=ti;
        int at=0;
        for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)for(int k=j+1;k<12;k++){
            int t=w[at++]-'1';assert(t>=-1&&t<=1);
            z.chi[i][j][k]=z.chi[j][k][i]=z.chi[k][i][j]=t;
            z.chi[i][k][j]=z.chi[k][j][i]=z.chi[j][i][k]=-t;
        }
        A.push_back(z);
    }
    map<array<int,11>,vector<Root>> idx;
    for(int i=0;i<(int)A.size();i++) for(int p=0;p<12;p++) for(int s:{-1,1}){
        Root r(i,p,s);idx[r.key].push_back(r);
    }
    cout<<"affine types "<<A.size()<<" keys "<<idx.size()<<endl;
    long long tot=0;
    for(int i=0;i<(int)A.size();i++){
        int num=0;
        for(int p=0;p<12;p++){
            Root r(i,p,1);
            long long prev=passes;
            for(auto &s:idx[r.key]){
                tested++;
                Perm f{};f[p]=s.p;
                extend(r,s,0,0,f);
            }
            num+=(passes!=prev);
        }
        tot+=num;
    }
    cout<<"tested pairs "<<tested<<" labeled matches "<<passes<<" neighbor positions "<<tot<<endl;
    for(auto &[d,n]:byDegree)cout<<d.first<<"+"<<d.second<<" "<<n<<"\n";
    assert(A.size()==3020 && tested==29091024 && passes==51664);
    assert(!candidateCounts.empty());
    cout<<"candidate counts min "<<candidateCounts.begin()->first
        <<" max "<<candidateCounts.rbegin()->first<<"\n";
    cout<<"packing calls "<<calls<<" target "<<threshold<<" matches surviving "<<alive<<endl;
    if(threshold==56 && alive) return 2;
    if(threshold==55 && alive!=125) return 3;
    return 0;
}

