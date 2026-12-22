#include <math.h>
#include <stdint.h>
#define EXP(n) __attribute__((export_name(#n))) n
#define BK 64
extern unsigned char __heap_base;
static uintptr_t top;
uintptr_t EXP(mark)(void){ if(!top) top=(uintptr_t)&__heap_base; return top; }
void EXP(reset)(uintptr_t m){ top=m; }
void* EXP(alloc)(int n){
  uintptr_t p=(mark()+7)&~7u; top=p+n;
  uintptr_t have=__builtin_wasm_memory_size(0)*65536u;
  if(top>have && __builtin_wasm_memory_grow(0,(top-have+65535)/65536)==(size_t)-1) __builtin_trap();
  return (void*)p;
}
/* v: 0ptr 1len 2start 3rel 4tau 5pos 6ls 7le 8loop 9step 10ch 11peak 12pan 13delay 14att 15hold 16decay 17sus
      18fc 19fmod 20ma 21mh 22md 23ms 24q 25vib 26rate 27vdelay 28scoop 29sdur 30filter */
#define NV 31
/* e: frame ch gain pan bend rev cho */
#define NE 7
static float comb[2][4][2048], cst[2][4], ap[2][2][1024], cho[4096];
void EXP(render)(const double*v,int nv,const double*e,int ne,float*L,float*R,int frames,double sr){
  struct S{double pos,lv;float z1,z2;int done;} *st=alloc(nv*sizeof *st);
  for(int i=0;i<nv;i++) st[i]=(struct S){v[i*NV+5],0,0,0,0};
  __builtin_memset(comb,0,sizeof comb); __builtin_memset(cst,0,sizeof cst);
  __builtin_memset(ap,0,sizeof ap); __builtin_memset(cho,0,sizeof cho);
  double g[16]={0},pan[16]={0},bend[16]={0},rs[16]={0},cs[16]={0};
  static float bus[16][2][BK];
  const int cl[4]={1557,1617,1491,1422}, al[2]={556,341};
  int ei=0,w=0;
  for(int f=0;f<frames;f+=BK){
    int n=frames-f<BK?frames-f:BK;
    for(;ei<ne && e[ei*NE]<f+BK;ei++){const double*x=e+ei*NE;int c=x[1];
      g[c]=x[2];pan[c]=x[3];bend[c]=x[4];rs[c]=x[5];cs[c]=x[6];}
    __builtin_memset(bus,0,sizeof bus);
    for(int i=0;i<nv;i++){
      const double*p=v+i*NV; struct S*s=st+i;
      if(s->done || p[2]>=f+n) continue;
      int c=p[10], from=p[2]>f?(int)(p[2]-f):0;
      double t=(f+n-p[2])/sr, x=t-p[13], lv;
      int rel=p[3]<f+n;
      if(rel) lv=s->lv*exp(-n/sr/p[4]);
      else if(x<0) lv=0;
      else if(x<p[14]) lv=p[11]*x/p[14];
      else { double d=x-p[14]-p[15]; lv=p[11];
        if(d>0 && p[17]<1) lv*= d<p[16]?pow(p[17],d/p[16]):p[17]; }
      double cents=bend[c];
      if(p[25]>0 && t>p[27]){ double a=(t-p[27])/0.4; cents+=p[25]*(a<1?a:1)*sin(6.283185307*p[26]*t); }
      if(t<p[29]) cents-=p[28]*(1-t/p[29]);
      double step=p[9]*exp2(cents/1200), pos=s->pos;
      float a0=s->lv, da=(lv-s->lv)/(n-from), b0=1,b1=0,a1=0,a2=0;
      if(p[30]){
        double m=0,y=t;
        if(p[19]){ if(y<p[20]) m=y/p[20]; else if((y-=p[20])<p[21]) m=1;
          else { y=(y-p[21])/p[22]; m=1-y; if(m<p[23]) m=p[23]; } }
        double fc=p[18]+p[19]*m; if(fc>13500) fc=13500;
        double hz=8.176*exp2(fc/1200); if(hz>sr*0.45) hz=sr*0.45; if(hz<20) hz=20;
        double om=6.283185307*hz/sr, q=pow(10,p[24]/20), al_=sin(om)/(2*q), co=cos(om), i0=1/(1+al_);
        b1=(1-co)*i0; b0=b1*0.5f; a1=-2*co*i0; a2=(1-al_)*i0;
      }
      const int16_t*d=(const int16_t*)(uintptr_t)p[0];
      double len=p[1], le=p[7], span=le-p[6]; int loop=p[8];
      double an=(p[12]+1)*0.785398163; float gl=cos(an)/32768, gr=sin(an)/32768;
      float z1=s->z1,z2=s->z2;
      for(int k=from;k<n;k++){
        if(loop && pos>=le) pos-=span*floor((pos-p[6])/span);
        int j=pos; if(j>=len-1){s->done=1;break;}
        float y=d[j]+(d[j+1]-d[j])*(float)(pos-j);
        if(p[30]){ float o=b0*y+z1; z1=b1*y-a1*o+z2; z2=b0*y-a2*o; y=o; }
        a0+=da; y*=a0; bus[c][0][k]+=y*gl; bus[c][1][k]+=y*gr; pos+=step;
      }
      s->pos=pos; s->lv=lv; s->z1=z1; s->z2=z2;
      if(rel && lv<1e-4) s->done=1;
    }
    float rv[BK]={0}, ch[BK]={0};
    for(int k=0;k<n;k++) L[f+k]=R[f+k]=0;
    for(int c=0;c<16;c++){
      double a=(pan[c]<=0?pan[c]+1:pan[c])*1.570796327; float co=cos(a),si=sin(a);
      for(int k=0;k<n;k++){
        float l=bus[c][0][k]*g[c], r=bus[c][1][k]*g[c], ol,or_;
        if(pan[c]<=0){ol=l+r*co; or_=r*si;} else {ol=l*co; or_=r+l*si;}
        L[f+k]+=ol; R[f+k]+=or_; rv[k]+=(ol+or_)*rs[c]; ch[k]+=(ol+or_)*0.5f*cs[c];
      }
    }
    for(int k=0;k<n;k++,w++){
      float out[2]={0,0};
      for(int s=0;s<2;s++){
        for(int j=0;j<4;j++){ int len=cl[j]+s*23; float*b=comb[s][j]; int q=w%len; float y=b[q];
          cst[s][j]=y*0.65f+cst[s][j]*0.35f; b[q]=rv[k]*0.06f+cst[s][j]*0.86f; out[s]+=y; }
        for(int j=0;j<2;j++){ int len=al[j]+s*23; float*b=ap[s][j]; int q=w%len; float y=b[q];
          b[q]=out[s]+y*0.5f; out[s]=y-out[s]; }
        double t=(f+k)/sr, dl=((s?0.021:0.014)+0.0025*sin(6.283185307*(s?0.83:0.6)*t))*sr, rp=w-dl+8192;
        int j=rp; float fr=rp-j;
        if(s==0) cho[w&4095]=ch[k];
        out[s]+=cho[j&4095]*(1-fr)+cho[(j+1)&4095]*fr;
      }
      L[f+k]+=out[0]; R[f+k]+=out[1];
    }
  }
}
