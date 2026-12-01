import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.deep', 'inspect.unchanged'],
	description: 'Changes deep inside an inspected state proxy trigger the callback; writes that do not change a value do not',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },

	test({ target, assert, flushSync, logs }) {
		const [push, same] = target.querySelectorAll('button');
		push.click();
		flushSync();
		same.click();
		flushSync();
		assert.deepEqual(logs, [
			['init', '{"nested":{"list":[1]}}'],
			['update', '{"nested":{"list":[1,2]}}']
		]);
	}
});
