import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.bind.readonly'],
	description: 'Assigning to a svelte:document binding does not change document',
	kind: 'runtime',
	ssrHtml: '<button>set</button><output></output>',
	test({ target, document, flushSync, assert }) {
		const before = document.visibilityState;
		target.querySelector('button').click();
		flushSync();
		assert.equal(document.visibilityState, before);
		assert.equal(target.querySelector('output').textContent, 'hidden-by-user');
	}
});
