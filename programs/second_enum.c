/* Second, independent program, written from the definitions of arXiv:1709.07366 and not from faces.c.
   Legs 0..nv-1, bubble = leg/n. col[b][i][x] = partner of x in colour i in bubble b.
   exhaustive: ./second_enum x n v (writes the maximal graphs to max_Kn_vv.txt)     random search for K_10: ./second_enum s STEPS   */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef int Col[9][10];
static int n,R,v,N,M[40]; static Col *C[4]; static long hist[200],nm; static FILE*out;
static Col S,G,W;                       /* standard, GA_10 (perfect), switched standard */
static void standard(Col c,int n){int R=n-1;for(int i=0;i<R;i++)for(int a=0;a<n;a++){ if(a==R)c[i][a]=i; else if(a==i)c[i][a]=R; else c[i][a]=((2*i-a)%R+R)%R; }}
static void ga10(Col c){ /* two copies x_a=a, y_a=5+a of Z_5 */
  for(int i=0;i<5;i++)for(int a=0;a<5;a++){int b=((2*i-a)%5+5)%5; if(a==i){c[i][a]=5+a;c[i][5+a]=a;}else{c[i][a]=b;c[i][5+a]=5+b;}}
  for(int j=1;j<5;j++)for(int a=0;a<5;a++){c[4+j][a]=5+(a+j)%5;c[4+j][5+(a+j)%5]=a;}}
static int cyc2(Col c,int n,int i,int j){int s=0,k=0;for(int a=0;a<n;a++)if(!(s>>a&1)){k++;int x=a;do{s|=1<<x;x=c[i][x];s|=1<<x;x=c[j][x];}while(x!=a);}return k;}
static void check(const char*nm,Col c,int n){int R=n-1,tot=0,mst=1;for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b){int k=0;for(int i=0;i<R;i++)k+=(c[i][a]==b&&c[i][b]==a);if(k!=1){printf("BAD %s\n",nm);exit(1);}}
  for(int i=0;i<R;i++)for(int j=0;j<i;j++){int q=cyc2(c,n,i,j);tot+=q;if(q>1)mst=0;} printf("colouring %-9s n=%d proper, two-colour cycles %d of minimum %d, MST=%d\n",nm,n,tot,R*(R-1)/2,mst);}
static int faces(void){int f=0;for(int i=0;i<R;i++){unsigned long long s=0;for(int a=0;a<N;a++)if(!(s>>a&1)){f++;int x=a;do{s|=1ULL<<x;x=M[x];s|=1ULL<<x;x=x/n*n+(*C[x/n])[i][x%n];}while(x!=a);}}return f;}
static int conn(void){int p[4];for(int b=0;b<v;b++)p[b]=b;for(int x=0;x<N;x++){int a=p[x/n],b=p[M[x]/n];if(a!=b)for(int k=0;k<v;k++)if(p[k]==a)p[k]=b;}for(int b=1;b<v;b++)if(p[b]!=p[0])return 0;return 1;}
static void rec(int x){while(x<N&&M[x]>=0)x++;if(x==N){nm++;if(conn()){int f=faces();hist[f]++;if(4*f>=4*R+v*R*(R-1)){if(4*f>4*R+v*R*(R-1)){printf("VIOLATION\n");exit(1);}for(int a=0;a<N;a++)fprintf(out,"%d ",M[a]);fprintf(out,"\n");}}return;}
  for(int y=x+1;y<N;y++)if(M[y]<0){M[x]=y;M[y]=x;rec(x+1);M[x]=M[y]=-1;}}
static unsigned long long z=0x9E3779B97F4A7C15ULL;static unsigned rn(unsigned m){z^=z<<7;z^=z>>9;return (z>>11)%m;}
static double u01(void){return rn(1<<30)/(double)(1<<30);}
static int elem(void){if(v!=2)return 0;for(int x=0;x<n;x++)if(M[x]<n)return 0;for(int i=0;i<R;i++)for(int x=0;x<n;x++)if(M[(*C[0])[i][x]]!=n+(*C[1])[i][M[x]-n])return 0;return 1;}
static void sw(int x,int y){int p=M[x],q=M[y];if(p==y||x==y)return;M[x]=y;M[y]=x;M[p]=q;M[q]=p;}
static void rnd(void){int l[40];for(int i=0;i<N;i++)l[i]=i;for(int i=N-1;i>0;i--){int j=rn(i+1),t=l[i];l[i]=l[j];l[j]=t;}for(int i=0;i<N;i+=2){M[l[i]]=l[i+1];M[l[i+1]]=l[i];}}
static void search(const char*nm,int v_,int melstart,long steps,int maxhalf){ /* maxhalf: M1 best for v=3 start */
  v=v_;N=n*v;int B4=4*R+v*R*(R-1),best=0,bestnon=0;long eq=0,eqel=0,ev=0,runs=0;int sv[40];
  while(ev<steps){runs++;
    if(melstart){for(int x=0;x<n;x++){M[x]=n+x;M[n+x]=x;} if(v==3){int l[10];for(int i=0;i<n;i++)l[i]=i;for(int i=n-1;i>0;i--){int j=rn(i+1),t=l[i];l[i]=l[j];l[j]=t;}for(int i=0;i<n;i+=2){M[2*n+l[i]]=2*n+l[i+1];M[2*n+l[i+1]]=2*n+l[i];} }
      int k=1+rn(8);do{for(int j=0;j<k;j++)sw(rn(N),rn(N));}while(!conn());}
    else do rnd();while(!conn());
    int f=faces();double T0=melstart?0.8:2.5;long len=melstart?400:60000;
    for(long s=0;s<len&&ev<steps;s++){double T=T0*(1-(double)s/len)+0.15;memcpy(sv,M,sizeof sv);sw(rn(N),rn(N));if(!conn()){memcpy(M,sv,sizeof sv);continue;}int g=faces();ev++;
      if(4*g>B4){printf("VIOLATION %s v=%d F=%d\n",nm,v,g);exit(1);}
      if(4*g==B4){eq++;if(elem())eqel++;}else if(g>bestnon)bestnon=g;
      if(g>best)best=g;
      if(4*g==B4&&melstart){memcpy(M,sv,sizeof sv);continue;}      /* do not fall back into the melon */
      if(g>=f||u01()<exp((g-f)/T))f=g;else memcpy(M,sv,sizeof sv);}}
  printf("search %-22s v=%d start=%s evals=%ld runs=%ld bound=%.2f max=%d hits of bound=%ld (all elementary: %s) best other=%d\n",nm,v,melstart?"melon":"random",ev,runs,B4/4.,best,eq,eq==eqel?"yes":"NO",bestnon);fflush(stdout);}
int main(int c,char**a){
  if(a[1][0]=='x'){n=atoi(a[2]);v=atoi(a[3]);R=n-1;N=n*v;standard(S,n);check("standard",S,n);for(int b=0;b<4;b++)C[b]=&S;for(int i=0;i<N;i++)M[i]=-1;char fn[40];sprintf(fn,"max_K%d_v%d.txt",n,v);out=fopen(fn,"w");rec(0);fclose(out);
    int m=199;while(!hist[m])m--;printf("exhaustive K%d v=%d matchings=%ld bound=%.2f maxF=%d count=%ld; hist top:",n,v,nm,R+v*R*(R-1)/4.,m,hist[m]);for(int k=m;k>m-4&&k>0;k--)printf(" %d:%ld",k,hist[k]);printf("\n");return 0;}
  n=10;R=9;standard(S,10);ga10(G);standard(W,10);
  {int d=0;for(int i=0;i<R&&!d;i++)for(int j=0;j<i&&!d;j++)if(cyc2(W,10,i,j)>1){int x=0;d=1;do{int p=W[i][x],q=W[j][p];x=q;}while(x!=0);int s=0;x=0;do{s|=1<<x;x=W[i][x];s|=1<<x;x=W[j][x];}while(x);for(int y=0;y<10;y++)if(s>>y&1){int t=W[i][y];W[i][y]=W[j][y];W[j][y]=t;}}}
  check("standard",S,10);check("GA10",G,10);check("switched",W,10);
  Col*T[3]={&S,&G,&W};const char*nn[3]={"standard","GA10","switched"};long st=atol(a[2]);out=stdout;
  for(int k=0;k<3;k++){for(int b=0;b<4;b++)C[b]=T[k];v=1;N=10;memset(hist,0,sizeof hist);nm=0;for(int i=0;i<N;i++)M[i]=-1;rec(0);int m=199;while(!hist[m])m--;printf("exhaustive %s v=1 matchings=%ld max=%d (bound %.1f, elementary bound n^2/4=%d)\n",nn[k],nm,m,9+18.,25);
    search(nn[k],2,1,st,0);search(nn[k],2,0,st,0);search(nn[k],3,1,st,0);search(nn[k],3,0,st,0);}
  C[0]=&S;C[1]=&G;C[2]=&W;search("mixed std/GA10",2,0,st,0);search("mixed std/GA10/switched",3,0,st,0);C[1]=&W;search("mixed std/switched",2,1,st,0);
  return 0;}
