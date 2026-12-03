import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.update', 'svelte-boundary.catch.update-outside-derived'],
	description: 'A derived declared in the script and read by template expressions in two sibling boundaries, after state that each expression reads first: the expressions are already known to be dirty, so each runs, the derived throws inside it, and each boundary handles the exception',
	kind: 'runtime',
	test({ target, flushSync, logs, assert }) {
		const button = target.querySelector('button');
		button.click();
		button.click();
		flushSync();
		assert.deepEqual(logs, ['error caught 1', 'error caught 2']);
	}
});
