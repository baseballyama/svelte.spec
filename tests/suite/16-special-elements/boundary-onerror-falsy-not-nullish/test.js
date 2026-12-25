import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.failed', 'svelte-boundary.onerror-throws'],
	description: 'When a boundary with a failed snippet has an onerror that is falsy but not nullish, calling it throws a TypeError, which goes to the enclosing boundary, and the failed snippet is not rendered',
	kind: 'runtime',
	html: '<p>0</p><button>inc</button>',

	test({ target, flushSync, logs, assert }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>outer failed</p><button>inc</button>');
		assert.deepEqual(logs, [['outer onerror', true]]);
	}
});
