import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.unsafe-mutation"],
	description: "Mutating a SvelteMap created outside a derived throws state_unsafe_mutation while the derived is evaluated, even for no-op writes; untrack allows it",
	kind: "runtime",

	test({ module: m, assert }) {
		const map = new m.SvelteMap([['a', 1]]);
		const attempt = (fn) =>
			m.inDerived(() => {
				try {
					fn();
					return 'ok';
				} catch (e) {
					return /state_unsafe_mutation/.test(e.message) ? 'state_unsafe_mutation' : String(e);
				}
			})();
		assert.equal(attempt(() => map.set('a', 2)), 'state_unsafe_mutation');
		assert.equal(attempt(() => map.set('a', 1)), 'state_unsafe_mutation');
		assert.equal(attempt(() => map.delete('x')), 'state_unsafe_mutation');
		assert.equal(attempt(() => map.delete('a')), 'state_unsafe_mutation');
		const empty = new m.SvelteMap();
		assert.equal(attempt(() => empty.clear()), 'state_unsafe_mutation');
		assert.deepEqual([...map], [['a', 1]]);
		assert.equal(attempt(() => m.untrack(() => map.set('a', 3))), 'ok');
		assert.equal(map.get('a'), 3);
	}
});
