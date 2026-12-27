import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.dev.equality-array-methods'],
	description:
		'In development mode, includes with a fromIndex returns false although an element before fromIndex has a getter that throws, as it does in production mode (client only; expected failure: the check of the reference reads that element)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	test({ assert, logs }) {
		assert.deepEqual(logs, [false]);
	}
});
