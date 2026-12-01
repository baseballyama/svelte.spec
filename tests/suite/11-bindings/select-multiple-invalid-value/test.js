import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.multiple-invalid'],
	description: 'In development mode, a non-array, non-nullish value bound to a multiple select emits select_multiple_invalid_value and keeps the selection',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['select_multiple_invalid_value'],

	test({ target, assert, flushSync }) {
		const [select] = target.querySelectorAll('select');
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.deepEqual([...select.options].map((o) => o.selected), [true, false]);
	}
});
