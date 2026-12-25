export const out = [];
let x0 = $state(0);
let x1 = $state(1);
$: { out.push(1); if (x1) break $; else {  } out.push(2); }
$: a: { if (x0) break $; else break a; out.push(3); }
out.push(4);
export const get0 = () => x0;
export const set0 = (v) => {
	x0 = v;
};
export const get1 = () => x1;
export const set1 = (v) => {
	x1 = v;
};
