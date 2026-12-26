import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.teardown', 'svelte-boundary.onerror'],
	description: 'When the cleanups of two attachments throw while a block removes their element, the enclosing boundary handles both exceptions',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>off</button> failed');
		assert.deepEqual([...logs].sort(), ['cleanup a', 'cleanup b', 'onerror a', 'onerror b']);
	}
});
