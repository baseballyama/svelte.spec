import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.onerror-throws'],
	description: 'Without an enclosing boundary, the exception thrown by onerror propagates and the failed snippet is not rendered',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>0</p><button>inc</button>',
	runtimeError: 'spec_onerror_error',
	test({ target, flushSync, assert }) {
		target.querySelector('button').click();
		try {
			flushSync();
		} finally {
			assert.htmlEqual(target.innerHTML, '<button>inc</button>');
		}
	}
});
