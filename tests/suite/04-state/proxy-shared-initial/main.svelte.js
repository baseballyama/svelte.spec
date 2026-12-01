export function run() {
	const shared = { n: 1 };
	const s = $state({ a: shared, b: shared });
	const distinct = s.a !== s.b;
	s.a.n = 2;
	return [distinct, s.a.n, s.b.n];
}
