import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.tag-same'],
	description: 'Re-evaluating the tag to the same string keeps the element',
	kind: 'runtime',
	html: '<p title="0"><input></p><button>inc</button>',
	test({ target, flushSync, assert }) {
		const p = target.querySelector('p');
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('p'), p);
		assert.equal(p.title, '1');
	}
});
