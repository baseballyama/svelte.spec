import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.mediaquery.construct","lib.reactivity.mediaquery.current"],
	description: "The constructor calls matchMedia once; current returns the list's matches, also outside a reaction",
	kind: "runtime",

	test({ module: m, assert, window }) {
		const before = window.__specMedia.lists.length;
		const mq = new m.MediaQuery('(min-width: 11px)', true);
		assert.equal(window.__specMedia.lists.length, before + 1);
		assert.equal(mq.current, false);
		window.__specMedia.set('(min-width: 11px)', true);
		assert.equal(mq.current, true);
		window.__specMedia.set('(min-width: 11px)', false);
		assert.equal(mq.current, false);
		assert.equal(window.__specMedia.lists.length, before + 1);
	}
});
