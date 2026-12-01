export function run() {
	const data = $state({ a: () => {} });
	return typeof $state.snapshot(data).a;
}
