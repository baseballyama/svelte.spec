import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.allowed', 'scope.resolution'],
	description: 'Near miss: an assignment in a nested function to a let that shadows a top-level const resolves to the let and is allowed, in the script and in a template function',
	kind: 'runtime',
	html: '<button>1 hello</button>',

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [2]);
	}
});
