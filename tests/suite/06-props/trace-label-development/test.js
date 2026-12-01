import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.label'],
	description: 'In development mode, the label expression is evaluated once per invocation of the traced function; server rendering never evaluates it',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>2</button>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(logs.filter((entry) => entry === 'label').length, 2);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
