export function run() {
	const s = $state({ a: 1 });
	Object.freeze(s);
}
