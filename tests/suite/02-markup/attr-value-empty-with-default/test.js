import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.value-property'],
	description: 'A value that is the empty String is applied, so the input is empty although it has a default value (expected failure: the reference skips the assignment and the default shows)',
	kind: 'runtime',
	compileOptions: { runes: true },
	ssrHtml: '<input value=""><input value=""><input value="">',
	test({ target, assert }) {
		const inputs = [...target.querySelectorAll('input')];
		assert.deepEqual(inputs.map((input) => input.value), ['', '', '']);
		assert.deepEqual(inputs.map((input) => input.defaultValue), ['D', 'D', 'D']);
	}
});
