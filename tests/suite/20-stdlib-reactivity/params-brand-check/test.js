import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.builtins.brand"],
	description: "SvelteURLSearchParams.prototype methods throw a TypeError on a plain URLSearchParams",
	kind: "runtime",

	test({ module: m, assert }) {
		const plain = new URLSearchParams('a=1');
		assert.throws(() => m.SvelteURLSearchParams.prototype.get.call(plain, 'a'), TypeError);
		assert.throws(() => m.SvelteURLSearchParams.prototype.append.call(plain, 'a', '2'), TypeError);
	}
});
