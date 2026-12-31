#include "matrix.hpp"
// Exact small matrices. Bareiss with row pivoting, exact signed divisions.
int rank9(Mat9 m){
 int r=0,den=1;
 for(int j=0;j<9;j++){
  int i=r;while(i<9&&!m[i][j])++i;if(i==9)continue;
  swap(m[i],m[r]);int p=m[r][j];assert(abs(p)<36);
  for(int h=r+1;h<9;h++){
   for(int k=j+1;k<9;k++){
    int t=p*m[h][k]-m[r][k]*m[h][j];
    assert(t%den==0);m[h][k]=t/den;assert(abs(m[h][k])<36);
   }
   m[h][j]=0;
  }
  den=p;++r;
 }
 return r;
}
Mat9 square9(const Mat9 &m){
 Mat9 b={};
 for(int i=0;i<9;i++)for(int k=0;k<9;k++)if(m[i][k])
 for(int j=0;j<9;j++)b[i][j]+=m[i][k]*m[k][j];
 return b;
}


int main() {
  init(); int n=0,nall=0,passed=0; string line;
  while(getline(cin,line)){
    ++n;istringstream in(line); int w,u,k=0; Cells c={};
    assert(in>>w);
    while(in>>u){assert(k<9 && u>=0 && u<81 && (!k || u>c[k-1]));c[k++]=u;}
    assert(k>=4 && k+3*(w!=-1)<=9);
    for(int z=0;z<1<<(k-1);z++){
      ++nall; Tensor x={};int tag=0; bool good=true;
      for(int i=0;i<k;i++)x[c[i]]=(z>>i&1?-1:1)*(c[i]==w?2:1);
      for(int j=0;j<3;j++){
        Mat9 a=cut(x,j), b=square9(a); int d=rank9(a);
        if(d<4 || d>5 || d-rank9(b)!=4){good=false;break;}
        Smith<Mat9> f{a},g{b};if(f.reduce(1,1)!=d || g.reduce(1,1)!=d-4)++tag;
      }
      if(good){emit(cout,x,tag);++passed;}
    }
  }
  assert(n==9157 && nall==730096 && passed==201588);
  cerr<<"Weighted "<<n<<", signs modulo negation "<<nall<<", rational gate "<<passed<<"\n";
}
