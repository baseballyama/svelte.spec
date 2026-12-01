import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.dependencies'],
	description: 'An identifier reached from the left-hand side of an = assignment only through member expressions (here a computed key) is not a dependency; one inside a call in the key is',
	kind: 'runtime',
	html: '<button>a</button>',
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['one', 'two']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['one', 'two', 'two']);
	}
});
