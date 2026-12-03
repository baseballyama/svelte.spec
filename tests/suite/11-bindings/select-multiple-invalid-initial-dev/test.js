import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.multiple-invalid'],
	description: 'In development mode, a non-array, non-nullish value bound to a multiple select when the binding is set up emits select_multiple_invalid_value, leaves the initial selection unchanged and is not assigned (client and hydrate: the warning is a client runtime warning; the server rendering of a non-array value is not specified)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['select_multiple_invalid_value'],

	test({ target, assert }) {
		const [select] = target.querySelectorAll('select');
		const [output] = target.querySelectorAll('output');
		assert.deepEqual([...select.options].map((o) => o.selected), [true, false]);
		assert.equal(output.textContent, 'c');
	}
});
