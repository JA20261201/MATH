// C++17, no third-party dependencies. An independent exact finite check.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
struct Tree {
 vector<vector<int>> a;
 void edge(int x,int y){a[x].push_back(y);a[y].push_back(x);}
 string rootcode(int v,int p)const{vector<string>b;for(int x:a[v])if(x!=p)b.push_back(rootcode(x,v));sort(b.begin(),b.end());string s="(";for(auto &t:b)s+=t;return s+")";}
 string canon()const{int n=a.size();if(n==1)return "()";vector<int>d(n),q;for(int i=0;i<n;++i)if((d[i]=a[i].size())==1)q.push_back(i);
 int count=n;while(count>2){vector<int>nq;count-=q.size();for(int v:q)for(int x:a[v])if(--d[x]==1)nq.push_back(x);q.swap(nq);}
 if(q.size()==1)return rootcode(q[0],-1);assert(q.size()==2);return min(rootcode(q[0],-1),rootcode(q[1],-1));}
 static Tree parse(const string&s){Tree t;t.a.reserve(s.size()/2+1);vector<int>b;for(char c:s){if(c=='('){int v=t.a.size();t.a.emplace_back();if(!b.empty())t.edge(v,b.back());b.push_back(v);}else b.pop_back();}return t;}
 // Recursively eliminate leaves in dI-Adj, storing determinant of each
 // subtree and the product of its child determinants. A nonpositive pivot
 // is a non-positive-definite principal minor. For this census n<=18,d<=4,
 // every positive pivot <=d; all positive determinant products <=4^18.
 pair<int64_t,int64_t> det(int v,int p,int d)const{int64_t prod=1,val;vector<pair<int64_t,int64_t>> child;for(int w:a[v])if(w!=p){auto x=det(w,v,d);if(x.first<=0)return {0,0};prod*=x.first;child.push_back(x);}
 val=d*prod;for(auto [x,y]:child)val-=prod/x*y;return {max<int64_t>(0,val),prod};}
 bool high(int d)const{return det(0,-1,d).first==0;}
};
int main(){unordered_set<string> old={"()"};constexpr array<int,19> count={0,1,1,1,2,3,6,11,23,47,106,235,551,1301,3159,7741,19320,48629,123867};
 for(int n=2;n<=18;++n){unordered_set<string> next;next.reserve(count[n]*2);for(auto &s:old){auto t=Tree::parse(s);t.a.emplace_back();for(int v=0;v<n-1;++v){t.edge(v,n-1);next.insert(t.canon());t.a[v].pop_back();t.a.back().pop_back();}}
 assert(next.size()==static_cast<size_t>(count[n]));if(n==6||n==11||n==18){int d=n==6?2:n==11?3:4;set<vector<int>> types;int hits=0;for(auto &s:next){auto t=Tree::parse(s);if(t.high(d)){++hits;vector<int>deg;for(auto&v:t.a)if(v.size()>1)deg.push_back(v.size());sort(deg.begin(),deg.end());types.insert(deg);}}
 set<vector<int>> expect={{n-1},{2,n-2}};if(d==2)expect.insert({3,3});assert(types==expect);assert(hits==(d==2?3:2));cout<<"d="<<d<<" trees="<<next.size()<<" high="<<hits<<" interior-degree multisets:";for(auto &ds:types){cout<<" [";for(int x:ds)cout<<x<<",";cout<<"]";}cout<<endl;}
 old.swap(next);}
}
