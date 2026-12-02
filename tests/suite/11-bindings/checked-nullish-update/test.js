import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.checked.initial', 'bind.checked.nullish'],
	description: 'Changing the bound value of bind:checked to null after setup unchecks the input without assigning the bound value; a truthy non-boolean value checks it',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [input] = target.querySelectorAll('input');
		const [toNull, yes] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		toNull.click();
		flushSync();
		assert.equal(input.checked, false);
		assert.equal(output.textContent, 'null');
		yes.click();
		flushSync();
		assert.equal(input.checked, true);
		assert.equal(output.textContent, 'yes');
	}
});
