import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.window.exports"],
	description: "svelte/reactivity/window exports ten objects with a current property",
	kind: "runtime",

	test({ module: m, assert }) {
		const names = ['scrollX', 'scrollY', 'innerWidth', 'innerHeight', 'outerWidth', 'outerHeight', 'screenLeft', 'screenTop', 'online', 'devicePixelRatio'];
		assert.deepEqual(Object.keys(m.w).sort(), [...names].sort());
		for (const n of names) assert.ok('current' in m.w[n], n);
	},

	testServer({ module: m, assert }) {
		assert.equal(Object.keys(m.w).length, 10);
	}
});
