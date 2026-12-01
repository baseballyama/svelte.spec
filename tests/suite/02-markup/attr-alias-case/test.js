import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.alias-case', 'attr.runtime.case'],
	description: 'Uppercase spellings of boolean and alias attribute names are applied through their properties and serialized lowercased',
	kind: 'runtime',
	html: '<input formnovalidate="" readonly="">',
	test: ({ target, assert }) => {
		const input = target.querySelector('input');
		assert.equal(input.readOnly, true);
		assert.equal(input.required, false);
		assert.equal(input.formNoValidate, true);
	}
});
