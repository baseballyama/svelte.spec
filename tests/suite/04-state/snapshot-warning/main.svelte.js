export function run() {
	const data = $state({ a: () => {}, b: () => {}, c: 1 });
	const result = $state.snapshot(data).c;
	return [result, $state.snapshot(() => {}) !== undefined];
}
