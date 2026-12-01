import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.unsafe-mutation"],
	description: "add, delete and clear of a SvelteSet created outside a derived throw state_unsafe_mutation inside it, even when they would not change the set",
	kind: "runtime",

	test({ module: m, assert }) {
		const set = new m.SvelteSet([1]);
		const attempt = (fn) =>
			m.inDerived(() => {
				try {
					fn();
					return 'ok';
				} catch (e) {
					return /state_unsafe_mutation/.test(e.message) ? 'state_unsafe_mutation' : String(e);
				}
			})();
		assert.equal(attempt(() => set.add(2)), 'state_unsafe_mutation');
		assert.equal(attempt(() => set.add(1)), 'state_unsafe_mutation');
		assert.equal(attempt(() => set.delete(9)), 'state_unsafe_mutation');
		assert.equal(attempt(() => new m.SvelteSet().clear()), 'ok');
		const empty = new m.SvelteSet();
		assert.equal(attempt(() => empty.clear()), 'state_unsafe_mutation');
		assert.deepEqual([...set], [1]);
	}
});
