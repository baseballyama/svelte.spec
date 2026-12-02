import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.multiple-invalid'],
	description: 'In production mode too, a non-array bound value of a multiple select leaves the selection unchanged and emits select_multiple_invalid_value',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: false },
	runtimeWarnings: ['select_multiple_invalid_value'],

	test({ target, assert, flushSync }) {
		const [select] = target.querySelectorAll('select');
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.deepEqual([...select.options].map((o) => o.selected), [true, false]);
	}
});
