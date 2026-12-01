import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.unsafe-mutation"],
	description: "A writing method of a SvelteDate created outside a derived throws state_unsafe_mutation inside it and leaves the date unchanged",
	kind: "runtime",

	test({ module: m, assert }) {
		const date = new m.SvelteDate(0);
		const read = m.inDerived(() => {
			try {
				date.setTime(5);
				return 'ok';
			} catch (e) {
				return /state_unsafe_mutation/.test(e.message) ? 'state_unsafe_mutation' : String(e);
			}
		});
		assert.equal(read(), 'state_unsafe_mutation');
		assert.equal(date.getTime(), 0);
	}
});
