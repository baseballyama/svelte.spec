let n = $state(1);
let a = $derived(n);
const [b] = $derived([n]);
export function f() {
	var c = $derived.by(() => n * 2);
	return () => c;
}
export class A {
	d = $derived(n);
	constructor() {
		this.e = $derived(n);
	}
}
export const get = () => [a, b];
