import { writable } from 'svelte/store';
export const s = writable(0);
export const o = $state({ a: 1 });
export class C {
	#a = $state(0);
	b = $derived(this.#a + 1);
	constructor() { this.c = $state(1); }
}
export function f() {
	let n = $state(0);
	$effect(() => { n += 1; });
	return function () { return arguments.length + n; };
}
export default 1;
