import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.reset-destroyed'],
	description:
		'A reset function called by a teardown of the failed snippet while the boundary is being destroyed does nothing: the content is not created again (as part 3 of sveltejs/svelte error-boundary-reset-destroyed; client only: server rendering throws without transformError)',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>failed</p><button>hide</button>',
	runtimeWarnings: [],
	test({ target, flushSync, logs, assert }) {
		assert.deepEqual(logs, ['render', 'onerror']);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>hide</button>');
		assert.deepEqual(logs, ['render', 'onerror', 'destroy']);
	}
});
