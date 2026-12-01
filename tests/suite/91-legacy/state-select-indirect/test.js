import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.select-indirect'],
	description: 'A mutation rooted at the binding of a select bind:value also invalidates the bindings referenced around the select, such as the collection its options iterate',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual([...target.querySelectorAll('option')].map((o) => o.textContent), ['X', 'b']);
	}
});
