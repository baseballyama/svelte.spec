import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.mediaquery.server"],
	description: "In the server variant current is the fallback, or false, and matchMedia is not called",
	kind: "runtime",

	test({ module: m, assert }) {
		assert.equal(typeof m.MediaQuery, 'function');
	},

	testServer({ module: m, assert }) {
		const before = window.__specMedia?.lists.length;
		assert.equal(new m.MediaQuery('(min-width: 1px)', true).current, true);
		assert.equal(new m.MediaQuery('(min-width: 1px)').current, false);
		assert.equal(new m.MediaQuery('(min-width: 1px)', 'x').current, 'x');
		assert.equal(window.__specMedia?.lists.length, before);
	}
});
