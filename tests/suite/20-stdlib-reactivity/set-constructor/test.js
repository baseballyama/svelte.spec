import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.set.constructor"],
	description: "new SvelteSet(iterable) keeps distinct elements in order; empty for no argument, undefined and null; TypeError for a non-iterable",
	kind: "runtime",

	test({ module: m, assert }) {
		assert.deepEqual([...new m.SvelteSet([3, 1, 3, 2, 1])], [3, 1, 2]);
		assert.equal(new m.SvelteSet([3, 1, 3]).size, 2);
		assert.equal(new m.SvelteSet().size, 0);
		assert.equal(new m.SvelteSet(undefined).size, 0);
		assert.equal(new m.SvelteSet(null).size, 0);
		assert.deepEqual([...new m.SvelteSet('aba')], ['a', 'b']);
		assert.throws(() => new m.SvelteSet(5), TypeError);
	}
});
