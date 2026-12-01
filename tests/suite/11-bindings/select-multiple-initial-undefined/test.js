import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.multiple-initial-undefined'],
	description: 'For a multiple select whose bound value is undefined at mount, the binding takes an array of the values of the initially selected options (proposed expected failure: the reference writes the value of the first selected option, not an array)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert }) {
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, '["b","c"]');
	}
});
