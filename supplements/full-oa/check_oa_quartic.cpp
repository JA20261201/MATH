// Independent C++17 verification of the signed quotient count in (2,1,1).
// Enumerates *all* ordered words with A sorted, then solves x_v=-x_w
// by parity union-find, not the original per-multiset BFS.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <tuple>
#include <vector>
#include <map>
using namespace std;
using Word=array<int,4>;
struct DS {
 int par[32]={}, val[32]={}; bool bad[32]={};
 DS(int n){for(int i=0;i<n;i++)par[i]=i;}
 int root(int x){if(x==par[x])return x;int old=par[x];int r=root(old);val[x]^=val[old];return par[x]=r;}
 void neg(int x,int y){int a=root(x),b=root(y),d=val[x]^val[y]^1;if(a==b){if(d)bad[a]=true;return;}par[a]=b;val[a]=d;bad[b]=bad[b]||bad[a];}
};
int main(){int total=0;
 for(int s=1;s<=4;s++){
  const int S=(1<<s)-1;vector<pair<int,int>> e;int id[4][4]={};
  for(int i=0;i<s;i++)for(int j=i+1;j<s;j++){id[i][j]=id[j][i]=e.size();e.emplace_back(i,j);}
  vector<Word>w;map<Word,int>lookup;
  for(int a=0;a<s;a++)for(int b=a;b<s;b++)for(int c=0;c<s;c++)for(int d=0;d<s;d++){
   if(((1<<a)|(1<<b)|(1<<c)|(1<<d))!=S)continue;Word v{a,b,c,d};lookup[v]=w.size();w.push_back(v);
  }
  vector<tuple<int,int,int>> equations;
  for(int u=0;u<(int)w.size();u++)for(int i=0;i<4;i++)for(int j=max(i+1,2);j<4;j++){
   if(w[u][i]==w[u][j])continue;
   int group=i==2?2:j-2,edge=id[w[u][i]][w[u][j]];Word v=w[u];swap(v[i],v[j]);if(v[0]>v[1])swap(v[0],v[1]);
   int other=lookup.at(v);if(u<other)equations.emplace_back(u,other,1<<(group*e.size()+edge));
  }
  const int slice=(1<<e.size())-1,limit=1<<(3*e.size());vector<int> cover;for(auto [a,b]:e)cover.push_back((1<<a)|(1<<b));
  for(int mask=0;mask<limit;mask++){
   int a=mask&slice,b=(mask>>e.size())&slice,c=(mask>>(2*e.size()))&slice;
   DS ds(w.size()); for(auto [u,v,x]:equations)if(!(mask&x))ds.neg(u,v);int actual=0;
   for(int i=0;i<(int)w.size();i++)if(ds.root(i)==i&&!ds.bad[i])actual++;
   auto pairs=[&](int x,int y){int res=0;for(int i=0;i<(int)e.size();i++)if(x&(1<<i))for(int j=0;j<(int)e.size();j++)if(i!=j&&(y&(1<<j))&&(cover[i]|cover[j])==S)res++;return res;};
   int expected=1;
   if(s==2)expected=3*(__builtin_popcount(a)+__builtin_popcount(b)+__builtin_popcount(c))+__builtin_popcount(a&b);
   if(s>=3){int stars=0;
    if(s==4)for(int center=0;center<s;center++){int m=0;for(int j=0;j<s;j++)if(j!=center)m|=1<<id[j][center];stars+=((a&b&m)==m);}
    expected=(pairs(a,a)+pairs(b,b))/2+2*pairs(a,b)+pairs(a,c)+pairs(b,c)+stars;
   }
   if(actual>expected){cerr<<s<<" "<<mask<<" "<<actual<<" "<<expected<<"\n";return 1;}
  }
  total+=limit;cout<<s<<" labels, "<<w.size()<<" sorted words, "<<limit<<" constraints checked\n";
 }
 assert(total==262665);cout<<"Independent bound PASS ("<<total<<" masks)\n";
}
