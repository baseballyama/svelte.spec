import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.remove-content'],
	description:
		'When a component in a boundary throws on creation before its svelte:head is instantiated, its head content is not in the document, also when the server rendered it (only the client runs the effect that throws)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, document }) {
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>failed: oops</p>');
		assert.equal(document.head.querySelectorAll('meta[name^="spec-"]').length, 0);
	}
});
