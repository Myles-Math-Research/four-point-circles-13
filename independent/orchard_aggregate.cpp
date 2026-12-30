// SPDX-License-Identifier: MIT
// Count all labeled 12-point partial Steiner triple systems by deleting one point.
// No leave enumeration and no table of partial systems is used in this count.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <limits>
#include <unordered_map>
#include <vector>
using namespace std;
using u64=uint64_t;
constexpr int maxv=12;
using G=array<int,maxv>;
struct Entry {G adj,color; u64 cnt;};
using Cache=unordered_map<u64,vector<Entry>>;
static Cache memo[maxv+1][21];
static long long visits[maxv+1], entries[maxv+1];

static bool iso(int n, const G &a, const G &c, const Entry &T) {
  // Invariant: in each row of possible images all already decided
  // adjacencies and non-adjacencies are respected.
  int full=(1<<n)-1;
  G opts{};
  for (int i=0;i<n;i++) {
    for(int j=0;j<n;j++) if(c[i]==T.color[j]) opts[i] |= 1<<j;
    if(!opts[i]) return false;
  }
  auto dfs=[&](auto &&self,int todo,const G &choices)->bool{
    if(!todo) return true;
    int x=-1,lo=maxv+1;
    for(int z=todo;z;z&=z-1) {
      int i=countr_zero(unsigned(z));
      int sz=popcount(unsigned(choices[i]));
      if(sz<lo){x=i;lo=sz;}
    }
    if(!lo) return false;
    int rest=todo^(1<<x);
    for(int bits=choices[x];bits;bits&=bits-1){
      int y=countr_zero(unsigned(bits));
      G next{};
      bool ok=true;
      for(int z=rest;z;z&=z-1) {
        int i=countr_zero(unsigned(z));
        next[i]=choices[i]&~(1<<y)&(((a[x]>>i)&1) ? T.adj[y] : ~T.adj[y]);
        if(!next[i]) {ok=false; break;}
      }
      if(ok&&self(self,rest,next)) return true;
    }
    return false;
  };
  return dfs(dfs,full,opts);
}

u64 count_systems(int n, const G &adj, int k) {
  // Number of k unordered edge-disjoint triangles on the available-edge graph.
  if(!k) return 1;
  if(n<3) return 0;
  ++visits[n];
  int twice=0,odd=0,x=0;
  G d{},color{};
  for(int i=0;i<n;i++) {
    d[i]=popcount(unsigned(adj[i]));
    twice+=d[i]; odd+=d[i]%2;
    if(d[i]<d[x]) x=i;
  }
  if(twice-6*k<odd) return 0;
  // Signatures only filter possible isomorphisms. The exact test still runs.
  for(int i=0;i<n;i++){
    color[i]=d[i]*16000;
    for(int z=adj[i];z;z&=z-1){
      int j=countr_zero(unsigned(z));
      color[i]+=d[j]*128+popcount(unsigned(adj[i]&adj[j]));
    }
  }
  G bag=color;
  sort(bag.begin(),bag.end());
  u64 key=0;
  for(int v:bag) key=key*1000003+v;
  auto &bucket=memo[n][k][key];
  for(auto &entry:bucket) if(iso(n,adj,color,entry)) return entry.cnt;
  // Delete x. Match some neighbors of x in the available graph.
  auto erasebit=[&](int z){return (z&((1<<x)-1))|((z>>(x+1))<<x);};
  G H{};
  for(int i=0;i<n;i++)if(i!=x) H[i-(i>x)]=erasebit(adj[i]);
  int M=erasebit(adj[x]);
  auto visit=[&](auto &&self,int left,int t,int waste)->u64{
    if(t>k||waste>twice/2-3*k) return 0;
    if(!left) return count_systems(n-1,H,k-t);
    int a=countr_zero(unsigned(left));
    left^=1<<a;
    u64 ans=self(self,left,t,waste+1); // leave edge x-a unused
    for(int z=left&H[a];z;z&=z-1){
      int b=countr_zero(unsigned(z));
      H[a]^=1<<b; H[b]^=1<<a;
      u64 add=self(self,left^(1<<b),t+1,waste);
      if(add>numeric_limits<u64>::max()-ans) throw "overflow";
      ans+=add;
      H[a]^=1<<b; H[b]^=1<<a;
    }
    return ans;
  };
  u64 ways=visit(visit,M,0,0);
  bucket.push_back({adj,color,ways}); ++entries[n];
  return ways;
}

int main(int argc,char **argv){
  int n=argc>1?stoi(argv[1]):12;
  if(n<4||n>12||n%2) return 1;
  G adj{};
  for(int i=0;i<n;i++) adj[i]=((1<<n)-1)^(1<<i);
  int top=n*(n-2)/6;
  for(int k=top;k>=max(1,top-2);k--) {
    u64 result=count_systems(n,adj,k);
    cout << "n=" << n << " k=" << k << " count=" << result << endl;
    if(n==12){
      constexpr u64 expected[3]={4588249881600ULL,220234291200ULL,1197504000ULL};
      if(result!=expected[k-18])return 2;
    }
  }
  for(int i=3;i<=n;i++)cout<< "states " << i << ' ' << entries[i] << " visits " << visits[i] << '\n';
}
