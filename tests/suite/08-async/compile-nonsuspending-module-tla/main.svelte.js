const base = await Promise.resolve(1);
let count = $state(base);

export function get() {
	return count;
}
