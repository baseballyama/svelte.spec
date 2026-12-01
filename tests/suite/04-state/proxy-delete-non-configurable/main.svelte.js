export function run() {
	const s = $state({ inner: Object.freeze({ k: 1 }) });
	let threw = null;
	try {
		delete s.inner.k;
	} catch (e) {
		threw = e instanceof TypeError;
	}
	return threw;
}
