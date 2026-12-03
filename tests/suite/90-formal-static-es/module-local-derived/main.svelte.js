let a = $state(0);
const d = $derived(a * 2);

export function get() {
	return d;
}
