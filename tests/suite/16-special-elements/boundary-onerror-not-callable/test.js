import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.able', 'svelte-boundary.onerror-throws', 'sec-boundaryfail'],
	description:
		'A boundary whose onerror is truthy but not callable (onerror={1}) is able to handle errors; calling onerror throws a TypeError, which goes to the enclosing boundary, and the inner failed snippet is not rendered',
	kind: 'runtime',
	html: '<p>0</p><button>inc</button>',
	test({ target, flushSync, logs, assert }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>outer failed</p><button>inc</button>');
		assert.deepEqual(logs, [['outer onerror', true]]);
	}
});
