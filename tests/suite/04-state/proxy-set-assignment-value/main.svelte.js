export function run() {
	const object = { a: 1 };
	const s = $state({ p: null });
	const result = (s.p = object);
	return [result === object, s.p !== object];
}
