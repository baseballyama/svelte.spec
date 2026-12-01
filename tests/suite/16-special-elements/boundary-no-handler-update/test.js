import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.no-handler-update'],
	description: 'An error thrown by an update inside a boundary without onerror or failed propagates out of flushSync and the content of the boundary stays in place',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>throw</button><p>some content</p>',
	test({ target, flushSync, assert }) {
		target.querySelector('button').click();
		assert.throws(() => flushSync(), (error) => error.code === 'spec_update_error');
		assert.htmlEqual(target.innerHTML, '<button>throw</button><p>some content</p>');
	}
});
