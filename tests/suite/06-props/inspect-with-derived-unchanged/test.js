import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.unchanged', 'inspect.with.update'],
	description: 'When a source read by an inspected derived changes but the derived value does not, the callback is not called (no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['init', 1]]);
	}
});
