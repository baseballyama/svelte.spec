import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.multiple-invalid'],
	description: 'Without dev mode, a non-array value of a multiple select leaves the selection unchanged and still emits the warning select_multiple_invalid_value, which is not restricted to development mode, on the client and during hydration',
	kind: 'runtime',
	runtimeWarnings: ['select_multiple_invalid_value'],
	test: ({ target, assert }) => {
		const select = /** @type {HTMLSelectElement} */ (target.querySelector('select'));
		assert.deepEqual([...select.selectedOptions].map((o) => o.textContent), ['a']);
	}
});
