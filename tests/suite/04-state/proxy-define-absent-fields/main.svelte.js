export function run() {
	const s = $state({});
	Object.defineProperty(s, 'x', { value: 1 });
	Object.defineProperty(s, 'y', { value: 2, writable: true, enumerable: true, configurable: true });
	return [s.x, s.y, Object.keys(s).join(',')];
}
