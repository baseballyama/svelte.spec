export function run() {
	const s = $state({});
	Object.defineProperty(s, 'x', { value: 1, writable: true, enumerable: false, configurable: true });
}
