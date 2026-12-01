import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.builtins.brand"],
	description: "SvelteURL accessors throw a TypeError on a plain URL",
	kind: "runtime",

	test({ module: m, assert }) {
		const plain = new URL('https://example.com/');
		const get = Object.getOwnPropertyDescriptor(m.SvelteURL.prototype, 'pathname').get;
		assert.throws(() => get.call(plain), TypeError);
		const sp = Object.getOwnPropertyDescriptor(m.SvelteURL.prototype, 'searchParams').get;
		assert.throws(() => sp.call(plain), TypeError);
	}
});
