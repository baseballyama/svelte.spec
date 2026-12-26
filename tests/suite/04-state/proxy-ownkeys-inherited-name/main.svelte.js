export function run() {
	const p = $state({ a: 1 });
	Object.defineProperty(p, 'toString', { value: 1 });
	const q = $state({ a: 1 });
	delete q.valueOf;
	q.valueOf = 2;
	return [Reflect.ownKeys(p), p.toString, Object.keys(q), q.valueOf];
}
