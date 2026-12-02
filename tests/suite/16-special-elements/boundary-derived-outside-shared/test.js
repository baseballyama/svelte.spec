import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.update', 'svelte-boundary.nested'],
	description: 'A derived declared in the script and read by template expressions in two boundaries: when it throws, each boundary handles the exception',
	kind: 'runtime',
	test({ target, flushSync, logs, assert }) {
		const button = target.querySelector('button');
		button.click();
		button.click();
		flushSync();
		assert.deepEqual(logs, ['error caught 1', 'error caught 2']);
	}
});
