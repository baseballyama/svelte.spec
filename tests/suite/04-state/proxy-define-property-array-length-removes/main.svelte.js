export function run() {
	const a = $state([1, 2, 3]);
	Object.defineProperty(a, 'length', { value: 1 });
	return [a.length, 1 in a, a[2], Object.keys(a)];
}
