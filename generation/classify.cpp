// SPDX-License-Identifier: MIT
// Classify packings of 17..20 triples on 12 letters by complement graph.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <string>
#include <vector>
#include <numeric>
using namespace std;
constexpr int N=12, FULL=(1<<N)-1, B=220;
constexpr char labels[]="0123456789ab";
using Vert=array<int,N>;
using Action=array<uint8_t,B>;
int id[N][N][N];
string key[B];
Vert A, masks, order, image, left_edges;
vector<Action> aut;
array<int,20> blocks;
int sizeB;
long long covers, reps, nodes, sumorbit;
ofstream tables[21];
void init_triangles(){
    int n=0;
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++){
        key[n]=string{labels[i],labels[j],labels[k]};
        array<int,3> t{i,j,k};
        do{id[t[0]][t[1]][t[2]]=n;}while(next_permutation(t.begin(),t.end()));
        n++;
    }
    assert(n==B);
}
int pc(int m){return __builtin_popcount(m);}
int lo(int m){return __builtin_ctz(m);}
void perms(int p, int freev){
    if(!freev){
        Action f;
        int n=0;
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++)
            f[n++]=id[image[i]][image[j]][image[k]];
        aut.push_back(f);
        return;
    }
    int x=order[p], bits=freev&masks[x];
    for(int i=0;i<p;i++){
        int y=order[i];
        bits &= ((A[x]>>y)&1) ? A[image[y]] : ~A[image[y]];
    }
    for(;bits;bits&=bits-1){
        image[x]=lo(bits);
        perms(p+1, freev^(bits&-bits));
    }
}
void save(){
    covers++;
    array<int,20> orig=blocks;
    sort(orig.begin(),orig.begin()+sizeB);
    int fix=0;
    // Lexicographic minimum of the sorted lists of triple IDs.
    for(auto const& f : aut){
        int a[20];
        for(int i=0;i<sizeB;i++){
            a[i]=f[orig[i]];
            if(a[i]<orig[0])return;
        }
        sort(a,a+sizeB);
        int i=0;
        while(i<sizeB && a[i]==orig[i])i++;
        if(i==sizeB) fix++;
        else if(a[i]<orig[i])return;
    }
    assert(fix>0 && aut.size()%fix==0);
    sumorbit+=aut.size()/fix;
    reps++;
    auto &out=tables[sizeB];
    for(int i=0;i<sizeB;i++)out<<key[orig[i]]<<(i==sizeB-1?'\n':' ');
}
void search(int b){
    nodes++;
    if(b==sizeB){ save(); return; }
    int x=-1,y=-1,ks=0,minq=N;
    for(int i=0;i<N;i++){
        for(int s=left_edges[i]&(~1u<<i);s;s&=s-1){
            int j=lo(s), c=left_edges[i]&left_edges[j], q=pc(c);
            if(q<minq){
                minq=q;x=i;y=j;ks=c;
                if(!q)return;
                if(q==1)goto branch;
            }
        }
    }
branch:
    assert(x>=0);
    for(;ks;ks&=ks-1){
        int k=lo(ks), a=(1<<x)|(1<<y)|(1<<k);
        blocks[b]=id[x][y][k];
        left_edges[x]^=a^(1<<x);left_edges[y]^=a^(1<<y);left_edges[k]^=a^(1<<k);
        search(b+1);
        left_edges[x]^=a^(1<<x);left_edges[y]^=a^(1<<y);left_edges[k]^=a^(1<<k);
    }
}
int main(int argc,char **argv){
    int lower=argc>1?stoi(argv[1]):18, upper=argc>2?stoi(argv[2]):20;
    assert(17<=lower&&lower<=upper&&upper<=20);
    const string prefix=argc>3?argv[3]:"classify";
    for(int t=lower;t<=upper;t++){ tables[t].open(prefix+to_string(t)+".txt"); assert(tables[t]); }
    init_triangles();
    string g;
    while(cin>>g){
        assert(g.size()==12&&g[0]=='K');
        A.fill(0);int m=0,n=0;
        for(int j=0;j<N;j++)for(int i=0;i<j;i++){
            if((g[1+n/6]-63)&(32>>(n%6))){ A[i]|=1<<j;A[j]|=1<<i;m++; }
            n++;
        }
        assert(m%3==0);
        sizeB=(66-m)/3;
        if(sizeB<lower||sizeB>upper)continue;
        for(int i=0;i<N;i++){
            assert(pc(A[i])%2==1);
            masks[i]=0;
            for(int j=0;j<N;j++)if(pc(A[i])==pc(A[j]))masks[i]|=1<<j;
            left_edges[i]=FULL^A[i]^(1<<i);
            order[i]=i;
        }
        sort(order.begin(),order.end(),[](int x,int y){return pc(masks[x])<pc(masks[y]);});
        aut.clear();perms(0,FULL);
        covers=nodes=reps=sumorbit=0;
        search(0);
        assert(covers==sumorbit);
        cout<<sizeB<<' '<<g<<' '<<aut.size()<<' '<<nodes<<' '<<covers<<' '<<reps<<endl;
    }
}
