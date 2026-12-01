export function run() {
	const o = $state({});
	const a = $state([]);
	return [Object.getPrototypeOf(o) === Object.prototype, Object.getPrototypeOf(a) === Array.prototype, Array.isArray(o), Array.isArray(a), a instanceof Array];
}
