#include "geo.h"
int main(){Geo g;for(int m=0;m<88;m++){printf("%d",g.mf[m]);for(int i=0;i<180;i++)printf(" %d",g.mv[m][i]);puts("");}for(int i=0;i<180;i++)printf("%d ",g.partner[i]);puts("");}
