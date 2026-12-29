// Certify a 41-dimensional linear-pencil obstruction simultaneously over
// every localization Z_(p), p odd. No random choices and no prime sampling.
// Input: each canonical signed high-precision candidate to be screened.
#include "matrix.hpp"
using Row=std::array<int,81>;
struct Cell { int a=0,b=0; };   // constant A and derivative L
using Both=std::array<std::array<Cell,81>,54>;
using ull=unsigned long long;
struct Check {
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
    // Choose a pivot that is a unit at every odd prime: +/- a power of 2.
    // If none is available, neither a nonzero rank nor an obstruction is inferred.
    for(r=start;r<41;r++){
      int pi=-1,pj=-1,val=100000000;bool any=false;
      for(int i=r;i<54 && val!=1;i++)for(int j=r;j<81;j++){
        int a=std::abs(x[i][j].a); if(!a)continue;
        any=true;int u=a;while(u%2==0)u/=2;while(u%3==0)u/=3;if(u!=1 || a>=val)continue;
        pi=i;pj=j;val=a;if(a==1)break;
      }
      if(pi<0){stopped_nonunit=any;return false;}
      if(pi!=r)std::swap(x[pi],x[r]);
      if(pj!=r)for(int i=r;i<54;i++)std::swap(x[i][r],x[i][pj]);
      if(x[r][r].a<0)for(int j=r;j<81;j++){x[r][j].a=-x[r][j].a;x[r][j].b=-x[r][j].b;}
      int piv=x[r][r].a; if(piv!=val)throw std::logic_error("pivot");
      // Pivot row and column scaling factors are powers of 2 whenever nontrivial.
      for(int i=r+1;i<54;i++)if(int a=x[i][r].a){
        int h=std::gcd(piv,std::abs(a)),f=piv/h,g=a/h;
        for(int j=r;j<81;j++)sub(x[i][j],x[r][j],f,g);
        if(x[i][r].a)throw std::logic_error("row");
      }
      for(int j=r+1;j<81;j++)if(int a=x[r][j].a){
        int h=std::gcd(piv,std::abs(a)),f=piv/h,g=a/h;
        for(int i=r+1;i<54;i++)sub(x[i][j],x[i][r],f,g);
        x[r][j].a=0;
      }
    }
    return true;
  }
  bool test(const Kmat&A,const Kmat&L,int &s,int &j){
    Both x;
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
int main(int argc,char**argv){
  init();std::array<Kmat,4> L;for(int k=0;k<4;k++)L[k]=pencil({},1,k);
  Check check;
  int n=0,miss=0,nby[4]={},skip=argc>1?atoi(argv[1]):0,lim=argc>2?atoi(argv[2]):0;
  std::map<std::pair<int,int>,int> pairs;
  std::string line;
  while(std::getline(std::cin,line)){
    if(skip-- >0)continue;
    if(lim&&n>=lim)break;
    ++n;int tag;auto y=decode(line,tag);
    bool ok=false;
    for(int k=0;k<4;k++){int s=0,j=0;bool b=check.test(pencil(y,0,k),L[k],s,j);
      if(b){pairs[{s,j}]++;nby[k]++;ok=true;break;}}
    if(!ok){++miss;std::cout<<line<<"\n";}
    if(n%10000==0)std::cerr<<"progress "<<n<<" missing "<<miss<<"\n";
  }
  std::cerr<<"rows "<<n<<" missing "<<miss<<" axis "<<nby[0]<<" "<<nby[1]<<" "<<nby[2]<<" "<<nby[3]
       <<" max-entry "<<check.maxmag<<" nonunit constant stops "<<check.stuck<<"\n";
  for(auto [p,k]:pairs)std::cerr<<"profile "<<p.first<<" "<<p.second<<" count "<<k<<"\n";
}
