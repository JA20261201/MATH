// Recover leading coefficients of genuine 41-minors of an integral pencil;
// coefficients need not be units at 2 or 3. No random choices or prime sampling.
// Input: each canonical signed high-precision candidate to be screened.
#include "matrix.hpp"
using Row=std::array<int,81>;
struct Cell { int a=0,b=0; };   // constant A and derivative L
using Both=std::array<std::array<Cell,81>,54>;
using ull=unsigned long long;
struct Check {
  struct Ex {int a=0,b=0;}; Ex rowf[54]{}, colf[81]{}, ans{}; int stage=0;
  static Ex exp23(int n){Ex e; while(n%2==0){e.a++;n/=2;}while(n%3==0){e.b++;n/=3;}if(n!=1)throw std::logic_error("not 2,3 smooth");return e;}
  static void times(Ex &e,Ex f){e.a+=f.a;e.b+=f.b;}
  long long coeff() const {if(ans.a<0||ans.b<0||ans.a+2*ans.b>57)throw std::logic_error("coefficient range");long long v=1ll<<ans.a;for(int i=0;i<ans.b;i++)v*=3;return v;}
  long long maxmag=0; int successes=0, next=0, stuck=0;
  void sub(Cell& a,const Cell& b,int f,int g) {
    long long u=(long long)f*a.a-(long long)g*b.a;
    long long v=(long long)f*a.b-(long long)g*b.b;
    // Bounds are explicit runtime checks, not integer overflow assumptions.
    if(llabs(u)>1000000 || llabs(v)>1000000)throw std::logic_error("huge entry");
    maxmag=std::max(maxmag,std::max(llabs(u),llabs(v)));
    a.a=int(u);a.b=int(v);
  }
  bool perform(Both &x,int start,int &r,bool& stopped_nonunit){
    // Choose pivots supported only on the integer primes 2 and 3.
    // If none is available, neither a nonzero rank nor an obstruction is inferred.
    for(r=start;r<41;r++){
      int pi=-1,pj=-1,val=100000000;bool any=false;
      for(int i=r;i<54 && val!=1;i++)for(int j=r;j<81;j++){
        int a=std::abs(x[i][j].a); if(!a)continue;
        any=true;int u=a;while(u%2==0)u/=2;while(u%3==0)u/=3;if(u!=1 || a>=val)continue;
        pi=i;pj=j;val=a;if(a==1)break;
      }
      if(pi<0){stopped_nonunit=any;return false;}
      if(pi!=r){std::swap(x[pi],x[r]);std::swap(rowf[pi],rowf[r]);}
      if(pj!=r){std::swap(colf[pj],colf[r]);for(int i=r;i<54;i++)std::swap(x[i][r],x[i][pj]);}
      if(x[r][r].a<0)for(int j=r;j<81;j++){x[r][j].a=-x[r][j].a;x[r][j].b=-x[r][j].b;}
      int piv=x[r][r].a;times(ans,exp23(piv));ans.a-=rowf[r].a+colf[r].a;ans.b-=rowf[r].b+colf[r].b; if(piv!=val)throw std::logic_error("pivot");
      // Pivot row and column scaling factors are supported on 2 and 3.
      for(int i=r+1;i<54;i++)if(int a=x[i][r].a){
        int h=std::gcd(piv,std::abs(a)),f=piv/h,g=a/h;
        times(rowf[i],exp23(f));for(int j=r;j<81;j++)sub(x[i][j],x[r][j],f,g);
        if(x[i][r].a)throw std::logic_error("row");
      }
      for(int j=r+1;j<81;j++)if(int a=x[r][j].a){
        int h=std::gcd(piv,std::abs(a)),f=piv/h,g=a/h;
        times(colf[j],exp23(f));for(int i=r+1;i<54;i++)sub(x[i][j],x[i][r],f,g);
        x[r][j].a=0;
      }
    }
    return true;
  }
  bool test(const Kmat&A,const Kmat&L,int &s,int &j){
    for(auto &u:rowf){u={};}
    for(auto &u:colf){u={};}
    ans={}; Both x;
    for(int i=0;i<54;i++)for(int k=0;k<81;k++)x[i][k]={A[i][k],L[i][k]};
    bool nonunit=false;
    if(perform(x,0,s,nonunit)){j=0;return true;}
    if(nonunit){stuck++;return false;}
    // Trailing constant is identically zero now, not merely zero mod a prime.
    for(int i=s;i<54;i++)for(int h=s;h<81;h++)x[i][h]={x[i][h].b,0};
    int combined=s;
    bool yes=perform(x,s,combined,nonunit);
    j=combined-s; return yes;
  }
};
int main(){
 init();std::array<Kmat,4>L;for(int k=0;k<4;k++)L[k]=pencil({},1,k);
 int n=0;Check ch;std::map<long long,int> hist;std::string line;
 while(std::getline(std::cin,line)){
  ++n;int tag;auto x=decode(line,tag);long long G=0;
  for(int k=0;k<4;k++){
    int s=0,j=0;
    if(ch.test(pencil(x,0,k),L[k],s,j))G=std::gcd(G,ch.coeff());
    if(G && G<=3)break;
  }
  hist[G]++;if(G>3||G==0)std::cout<<G<<" "<<line<<"\n";
  if(n%20000==0)std::cerr<<"processed "<<n<<"\n";
 }
 std::cerr<<"rows "<<n<<" max entry "<<ch.maxmag<<"\n";for(auto [g,h]:hist)std::cerr<<"gcd "<<g<<" count "<<h<<"\n";
}
