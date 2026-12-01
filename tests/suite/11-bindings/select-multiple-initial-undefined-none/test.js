import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.multiple-initial-undefined'],
	description: 'For a multiple select whose bound value is undefined at mount and that has no selected option, the binding does not assign the bound value',
	kind: 'runtime',

	test({ target, assert }) {
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, 'undefined');
	}
});
