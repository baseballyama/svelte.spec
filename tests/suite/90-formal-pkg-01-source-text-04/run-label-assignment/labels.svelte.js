export const out = [];
let x0 = $state(1);
let x1 = $state(0);
out.push(100);
$: x1 = x0 + 1;
$: out.push(x1);
x0 = 5;
out.push(x1);
export const get0 = () => x0;
export const set0 = (v) => {
	x0 = v;
};
export const get1 = () => x1;
export const set1 = (v) => {
	x1 = v;
};
