import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.update', 'svelte-boundary.onerror', 'svelte-boundary.failed', 'svelte-boundary.timing'],
	description: 'In async mode, an exception thrown by an update of the content is handled as in synchronous mode: onerror is called and the failed snippet rendered before flushSync returns',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<button>+</button><p>0</p>',
	test({ target, flushSync, logs, assert }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>+</button><p>failed too high</p>');
		assert.deepEqual(logs, ['onerror too high']);
	}
});
