import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.multiple-invalid'],
	description: 'Without dev mode, a non-array value of a multiple select leaves the selection unchanged and does not warn, on the client and during hydration',
	kind: 'runtime',
	runtimeWarnings: [],
	test: ({ target, assert }) => {
		const select = /** @type {HTMLSelectElement} */ (target.querySelector('select'));
		assert.deepEqual([...select.selectedOptions].map((o) => o.textContent), ['a']);
	}
});
