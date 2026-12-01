export function run() {
	const target = Object.defineProperty({ b: 1 }, 'fixed', {
		value: 1,
		writable: false,
		enumerable: true,
		configurable: true
	});
	const s = $state({ target, inner: Object.freeze({ k: 1 }) });
	s.target.fixed = 2;
	let threw = null;
	try {
		s.inner.k = 2;
	} catch (e) {
		threw = e instanceof TypeError;
	}
	return [s.target.fixed, threw, s.inner.k];
}
