import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.builtins.subclass"],
	description: "A SvelteSet is a Set: instanceof Set, and the built-in Set methods operate on its elements",
	kind: "runtime",

	test({ module: m, assert }) {
		const set = new m.SvelteSet([1]);
		assert.ok(set instanceof Set);
		assert.equal(Set.prototype.has.call(set, 1), true);
		Set.prototype.add.call(set, 2);
		assert.equal(set.has(2), true);
	}
});
