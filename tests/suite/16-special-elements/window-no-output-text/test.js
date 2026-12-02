import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.no-output'],
	description: 'svelte:window, svelte:document and svelte:body add no node or HTML at their position, also between text and expression tags',
	kind: 'runtime',
	html: 'a1bcd <span>e</span>',
	test({ target, assert }) {
		assert.equal(target.textContent.replace(/\s+/g, ' '), 'a1bcd e');
		assert.equal([...target.childNodes].filter((n) => n.nodeType === 1).length, 1);
	}
});
