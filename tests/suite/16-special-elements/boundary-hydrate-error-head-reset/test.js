import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.reset', 'svelte-boundary.remove-content'],
	description:
		'When a boundary whose content threw during its creation is reset, the head content of the new content is in the document once, also when the server had rendered it',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, document }) {
		flushSync();
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<b>content</b>');
		assert.equal(document.head.querySelectorAll('meta[name^="spec-"]').length, 1);
	}
});
