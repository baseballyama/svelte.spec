import { defineTest } from '#harness';

/** @param {HTMLSelectElement} s */
const selected = (s) => [...s.selectedOptions].map((o) => o.value);

export default defineTest({
	spec: ['html.select.multiple-nullish', 'html.select.multiple-invalid'],
	description: 'For a multiple select, a value that is null or undefined leaves the selection unchanged (initially, and after the value changes from an array) and does not cause the warning select_multiple_invalid_value in dev mode (near miss); hydration applies the client rule',
	kind: 'runtime',
	compileOptions: { dev: true, runes: true },
	runtimeWarnings: [],
	test: ({ target, assert, flushSync }) => {
		const [n, u] = target.querySelectorAll('button');
		const [s1, s2, s3] = target.querySelectorAll('select');
		assert.deepEqual(selected(s1), ['a']);
		assert.deepEqual(selected(s2), ['a']);
		assert.deepEqual(selected(s3), ['b']);
		n.click();
		flushSync();
		assert.deepEqual(selected(s3), ['b']);
		u.click();
		flushSync();
		assert.deepEqual(selected(s3), ['b']);
	}
});
