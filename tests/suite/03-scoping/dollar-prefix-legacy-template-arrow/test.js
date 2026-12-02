import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.dollar.unchecked', 'scope.dollar.depth'],
	description: 'Near miss: in legacy mode, a $-prefixed variable inside a template function is not checked',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<button>x</button>',

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [1]);
	}
});
