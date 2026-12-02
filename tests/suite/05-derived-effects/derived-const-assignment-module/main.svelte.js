let n = $state(1);
const d = $derived(n);
export function f() {
	d = 2;
}
