import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.remove-content', 'svelte-boundary.onerror-only'],
	description: 'The content is removed and its teardowns run before onerror; without failed nothing replaces it',
	kind: 'runtime',
	modes: ['client'],
	test({ target, flushSync, logs, assert }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button>');
		assert.deepEqual(logs, ['teardown', 'onerror, content present: false']);
	}
});
