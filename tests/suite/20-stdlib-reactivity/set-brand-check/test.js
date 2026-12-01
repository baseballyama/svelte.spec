import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.builtins.brand"],
	description: "SvelteSet.prototype.has, add and delete throw a TypeError on a plain Set",
	kind: "runtime",

	test({ module: m, assert }) {
		const plain = new Set([1]);
		assert.throws(() => m.SvelteSet.prototype.has.call(plain, 1), TypeError);
		assert.throws(() => m.SvelteSet.prototype.add.call(plain, 2), TypeError);
		assert.throws(() => m.SvelteSet.prototype.delete.call(plain, 1), TypeError);
	}
});
