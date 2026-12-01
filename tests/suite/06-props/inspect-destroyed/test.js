import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.destroy'],
	description: 'After the component that executed $inspect is destroyed, the callback is no longer called',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },

	test({ target, assert, flushSync, logs }) {
		const [hide, inc] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		hide.click();
		flushSync();
		inc.click();
		flushSync();
		assert.deepEqual(logs, [
			['init', 0],
			['update', 1]
		]);
	}
});
