export function run() {
	const fn = () => {};
	const symbol = Symbol('s');
	const data = $state({ a: 1, fn });
	return [$state.snapshot(fn) === fn, $state.snapshot(symbol) === symbol, $state.snapshot(data).fn === fn];
}
