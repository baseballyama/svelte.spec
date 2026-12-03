import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.tag-same'],
	description: 'Re-evaluating the tag expression to the same string keeps the element',
	kind: 'runtime',
	html: '<p title="0"><input></p><button>inc</button>',
	test({ target, flushSync, assert, logs }) {
		const p = target.querySelector('p');
		const input = target.querySelector('input');
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		// the tag expression was evaluated again (how many times is not specified)
		assert.ok(logs.length >= 1);
		assert.ok(logs.every((line) => line === 'tag p'));
		assert.equal(target.querySelector('p'), p);
		assert.equal(target.querySelector('input'), input);
		assert.equal(p.title, '1');
	}
});
