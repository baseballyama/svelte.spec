import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.unsafe-mutation"],
	description: "Setters of a SvelteURL created outside a derived throw state_unsafe_mutation inside it",
	kind: "runtime",

	test({ module: m, assert }) {
		const url = new m.SvelteURL('https://example.com/p');
		const attempt = (fn) =>
			m.inDerived(() => {
				try {
					fn();
					return 'ok';
				} catch (e) {
					return /state_unsafe_mutation/.test(e.message) ? 'state_unsafe_mutation' : String(e);
				}
			})();
		assert.equal(attempt(() => (url.pathname = '/q')), 'state_unsafe_mutation');
		assert.equal(attempt(() => (url.href = 'https://a.test/')), 'state_unsafe_mutation');
		assert.equal(attempt(() => url.searchParams.append('a', '1')), 'state_unsafe_mutation');
		assert.equal(url.href, 'https://example.com/p');
	}
});
