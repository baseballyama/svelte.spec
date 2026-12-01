export function run() {
	const s = $state({});
	Object.defineProperty(s, 'x', {
		get() {
			return 1;
		},
		configurable: true,
		enumerable: true
	});
}
