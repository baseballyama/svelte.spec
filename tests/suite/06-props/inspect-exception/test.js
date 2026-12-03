import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.exception'],
	description: 'An exception thrown while evaluating the inspected values does not propagate; the callback is skipped for that evaluation and is called normally by the next evaluation that does not throw (whether the exception is reported, for example with console.error, is implementation-defined)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },

	test({ target, assert, flushSync, logs }) {
		const [replace, clear, restore] = target.querySelectorAll('button');
		replace.click();
		flushSync();
		clear.click();
		flushSync();
		assert.deepEqual(logs, [
			['init', 'a'],
			['update', 'b']
		]);
		restore.click();
		flushSync();
		assert.deepEqual(logs, [
			['init', 'a'],
			['update', 'b'],
			['update', 'c']
		]);
	}
});
