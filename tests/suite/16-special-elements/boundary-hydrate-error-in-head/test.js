import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.remove-content'],
	description:
		'When a component in the content of a svelte:head throws on creation, the boundary around the svelte:head removes the head content, also when the server rendered it (only the client runs the effect that throws)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, document }) {
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>failed: oops</p>');
		assert.equal(document.head.querySelectorAll('meta[name^="spec-"]').length, 0);
	}
});
