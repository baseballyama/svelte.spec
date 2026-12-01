import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.builtins.brand"],
	description: "SvelteMap.prototype.get, has and set throw a TypeError on a plain Map",
	kind: "runtime",

	test({ module: m, assert }) {
		const plain = new Map([['a', 1]]);
		assert.throws(() => m.SvelteMap.prototype.get.call(plain, 'a'), TypeError);
		assert.throws(() => m.SvelteMap.prototype.has.call(plain, 'a'), TypeError);
		assert.throws(() => m.SvelteMap.prototype.set.call(plain, 'a', 2), TypeError);
	}
});
