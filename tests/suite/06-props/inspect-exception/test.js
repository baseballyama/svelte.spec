import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.exception'],
	description: 'An exception thrown while evaluating the inspected values does not propagate; the callback is skipped for that evaluation',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },

	test({ target, assert, flushSync, logs }) {
		const [replace, clear] = target.querySelectorAll('button');
		replace.click();
		flushSync();
		clear.click();
		flushSync();
		assert.deepEqual(logs, [
			['init', 'a'],
			['update', 'b']
		]);
	}
});
