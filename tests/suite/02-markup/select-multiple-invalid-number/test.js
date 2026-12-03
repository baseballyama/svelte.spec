import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.multiple-invalid'],
	description: 'For a multiple select, a non-array value that matches no option (a number) warns in dev mode and leaves the selection unchanged, on the client and during hydration',
	kind: 'runtime',
	compileOptions: { dev: true },
	runtimeWarnings: ['select_multiple_invalid_value'],
	test: ({ target, assert }) => {
		const select = /** @type {HTMLSelectElement} */ (target.querySelector('select'));
		assert.deepEqual([...select.selectedOptions].map((o) => o.textContent), ['a']);
	}
});
