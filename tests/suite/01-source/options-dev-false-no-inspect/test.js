import { defineTest } from '#harness';

export default defineTest({
spec: ['options.dev.diagnostics'],
	description: 'With dev: false, development-only behavior does not happen',
	kind: 'runtime',
	compileOptions: { dev: false },

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, []);
	}
});
