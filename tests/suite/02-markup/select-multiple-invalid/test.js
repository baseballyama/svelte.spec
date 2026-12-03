import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.multiple-invalid'],
	description: 'A non-array value of a multiple select that matches the selected option keeps the selection and warns in dev mode, on the client and during hydration',
	kind: 'runtime',
	compileOptions: { dev: true },
	runtimeWarnings: ['select_multiple_invalid_value'],
	test: ({ target, assert }) => {
		const select = /** @type {HTMLSelectElement} */ (target.querySelector('select'));
		assert.deepEqual([...select.selectedOptions].map((o) => o.value), ['a']);
	}
});
