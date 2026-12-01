import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.production'],
	description: 'In production mode $inspect evaluates nothing and never calls the callback',
	kind: 'runtime',
	html: '<button>0</button>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, []);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
