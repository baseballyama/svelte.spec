import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.destroyed'],
	description: 'A teardown function that runs in the flush that destroys the component reads the value from before the batch, as for a source. Server mode is omitted because nothing is destroyed there',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>hide</button><p>1</p>',

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [[1, 2]]);
	}
});
