import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.builtins.brand"],
	description: "SvelteDate.prototype methods throw a TypeError on a plain Date",
	kind: "runtime",

	test({ module: m, assert }) {
		new m.SvelteDate(0);
		const plain = new Date(0);
		assert.throws(() => m.SvelteDate.prototype.getTime.call(plain), TypeError);
		assert.throws(() => m.SvelteDate.prototype.setTime.call(plain, 1), TypeError);
	}
});
