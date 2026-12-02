import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.effect'],
	description: 'The runtime error thrown when an effect in the content updates its own dependencies endlessly is handled by the boundary (client only: the loop needs an event)',
	kind: 'runtime',
	modes: ['client'],
	html: '<button>0</button>',
	test({ target, flushSync, logs, assert }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div class="error">An error occurred!</div>');
		assert.deepEqual(logs, [true]);
	}
});
