import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.update'],
	description: 'An error thrown when a template expression is re-evaluated is handled',
	kind: 'runtime',
	html: '<p>0</p><button>inc</button>',
	test({ target, flushSync, assert }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>failed: n=1</p><button>inc</button>');
	}
});
