export const s = $state({ a: 1, b: { c: 1 } });
s.a = 2;
s.b.c++;
s['a'] += 1;
[s.a] = [3];
delete s.a;
