export function run() {
	let calls = 0;
	const target = {
		get x() {
			return 1;
		},
		set x(v) {
			calls++;
		}
	};
	const s = $state(target);
	Object.defineProperty(s, 'x', { value: 5, writable: true, enumerable: true, configurable: true });
	return [s.x, calls];
}
