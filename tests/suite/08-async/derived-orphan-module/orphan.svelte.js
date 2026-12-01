let count = $state(1);
const doubled = $derived(await Promise.resolve(count * 2));

export function get() {
	return doubled;
}
