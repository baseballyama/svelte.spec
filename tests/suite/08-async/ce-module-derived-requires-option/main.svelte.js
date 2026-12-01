let count = $state(1);
let doubled = $derived(await Promise.resolve(count * 2));

export function get() {
	return doubled;
}
