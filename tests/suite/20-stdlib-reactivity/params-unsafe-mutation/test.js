import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.unsafe-mutation"],
	description: "Writing methods of a SvelteURLSearchParams created outside a derived throw state_unsafe_mutation inside it",
	kind: "runtime",

	test({ module: m, assert }) {
		const params = new m.SvelteURLSearchParams('a=1');
		const attempt = (fn) =>
			m.inDerived(() => {
				try {
					fn();
					return 'ok';
				} catch (e) {
					return /state_unsafe_mutation/.test(e.message) ? 'state_unsafe_mutation' : String(e);
				}
			})();
		assert.equal(attempt(() => params.append('b', '2')), 'state_unsafe_mutation');
		assert.equal(attempt(() => params.set('a', '1')), 'state_unsafe_mutation');
		assert.equal(attempt(() => params.delete('x')), 'state_unsafe_mutation');
		assert.equal(attempt(() => params.sort()), 'state_unsafe_mutation');
		assert.equal(params.toString(), 'a=1');
	}
});
