import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.dev.equality-array-methods'],
	description:
		'In development mode, lastIndexOf with a fromIndex of undefined or null searches index 0 only, as ECMAScript defines it (client only; expected failure: the reference searches the whole array)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	test({ assert, logs }) {
		assert.deepEqual(logs, [[-1, -1, 0, 1]]);
	}
});
