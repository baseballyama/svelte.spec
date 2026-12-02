import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.update', 'svelte-boundary.catch.effect'],
	description: 'An exception thrown by a derived of a component in the content, read by an effect, is handled by the boundary',
	kind: 'runtime',
	html: '<button>change</button>',
	test({ target, flushSync, assert }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>change</button><p>Error occurred</p>');
	}
});
