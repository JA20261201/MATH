#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std; using I=mpz_class;using ll=long long;
const ll U=10000000000LL; int logs[65537],globalG[54][337],hTable[337][32];
map<tuple<int,int,int,int>,int> heads;
map<tuple<int,int,int>,int> traces;
I po(int x,int n) {I t;mpz_ui_pow_ui(t.get_mpz_t(),x,n);return t;}
int llog(int P){if(!logs[P]&&P>1) logs[P]=693147LL*(mpz_sizeinbase(po(P,2048).get_mpz_t(),2)-1)/2048;return logs[P];}
ll budget(int w,int p){return w*U-3*1323645LL*100000-4591LL*llog(p);}
int gmax(int w,int R,int r){
 if(!r)return 65536;
 auto &g=globalG[w][R];if(!g){I v=4096*po(R,r)/po(r,r);g=v>65536?65536:v.get_si();}return g;
}
int hnum(int m,int a){auto &v=hTable[m][a];if(v)return v;
 int lo=4096,hi=65536; I t=po(4,a)*po(4096,m);
 while(lo<hi){int u=(lo+hi+1)/2;if(po(u,m)>t)hi=u-1;else lo=u;}return v=lo;}
int head(int R,int r,int m,int a){
 if(!r||!m)return 65536;auto K=make_tuple(R,r,m,a);auto it=heads.find(K);if(it!=heads.end())return it->second;
 int h=hnum(m,a),J=r-m,v=4096*R-h*m;
 int s=65536;
 if(v<0||(!v&&J)) s=0;
 else if(J&&v<h*J){I cap=4096*po(h,m)*po(v,J)/(po(4096,r)*po(J,J));if(cap<65536)s=cap.get_si();}
 return heads[K]=s;}
int isqrt(int n){int a=0;while((a+1)*(a+1)<=n)++a;return a;}
int tr(int m,int R,int p){ auto K=make_tuple(m,R,p);auto it=traces.find(K);if(it!=traces.end())return it->second;I b=po(16*m+R+8*min(p-14,isqrt(m*R)),m)/po(m,m);return traces[K]=(mpz_sizeinbase(b.get_mpz_t(),2)-1)/2; }
int mass(int a,int m,int R){
 static map<tuple<int,int,int>,bool> mm;auto K=make_tuple(a,m,R);if(mm.count(K))return mm[K];return mm[K]=po(R,m)>=po(4,a)*po(m,m);}
int main(){for(int q:{32,33})for(int w=41;w<=52;w++){long long bef=0,trace=0,total=0,pure=0;set<int>rs,js;int first=0;
for(int p=26;p<=w+1;p++){int z=w+1-p;for(int j=1;j<=22;j++){int e=max(0,3+j-z);
 if(e>4)continue;long long P0=1LL*(z+1)*(z+1)*(1LL<<(4*e));if(P0>65536)continue;
 ll B0=budget(w,P0);
 for(int R=1;R<16*j;R++){int x=1+(q-32)*R/16,r=R+45-w;
 if(r<0||2*R+x>q*j||2*(1000*(2+p+max(j,z-3))+161*(18-p))>=1000*(96-x)||2*(B0+(45-w)*U)<x*U)continue;
 int G=gmax(w,R,r);if(P0>G)continue;
 for(int c=0;c<=min(z,r);c++)for(int L=max({2*e,3+j-c+e,2*(3-c)+j+max(0,(2*R+x-j+q-2)/(q-1))});L<=7;L++){
 ll P=max(P0,1LL*(c+1)*(c+1)*(1LL<<(2*L)));if(P>G||P>65536)break;
 ll B=budget(w,P);if(2*(B+(45-w)*U)<x*U)break;
 for(int m=c?0:r;m<=min(r-c,R);m++){
 int D=2*m+2*(w-45)+x,d=max(0,D+2*max(0,c-j)),V=max(d,D+6-L),a=2*(d/q)+min(2,d%q);
 if((!m&&(V||a))||108*693147LL*a*100>B||V*1000LL*U>2074*(m*U+B)-116*693147LL*a*100000||!mass(a,m,R))continue;
 bef++;if(m&&tr(m,R,p)<V)continue;trace++;if(P>head(R,r,m,a))continue;total++;pure+=!m;js.insert(j);rs.insert(R);
 if(!first++)cout<<" first "<<R<<","<<p<<","<<j<<","<<m<<","<<c<<","<<L<<","<<V<<","<<a;
 }}}}}
 cout<<" q,w "<<q<<" "<<w<<" before/trace/all "<<bef<<" "<<trace<<" "<<total<<" pure "<<pure;if(total)cout<<" R "<<*rs.begin()<<".."<<*rs.rbegin()<<" j "<<*js.begin()<<".."<<*js.rbegin();cout<<endl;
}}
