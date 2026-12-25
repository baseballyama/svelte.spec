export const out = [];
let x0 = $state(2);
let x1 = $state(3);
$: { out.push(x1); x0 = x0 + x1; }
x1 = 4;
$: out.push(x0 + x1);
export const get0 = () => x0;
export const set0 = (v) => {
	x0 = v;
};
export const get1 = () => x1;
export const set1 = (v) => {
	x1 = v;
};
