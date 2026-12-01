export function run() {
	const s = $state({ inner: Object.freeze({ k: 1 }) });
	const result = [];
	try {
		s.inner.k = 1;
		result.push('same ok');
	} catch {
		result.push('same threw');
	}
	try {
		s.inner.k = 2;
		result.push('other ok');
	} catch (e) {
		result.push(e instanceof TypeError ? 'other TypeError' : 'other threw');
	}
	return result;
}
