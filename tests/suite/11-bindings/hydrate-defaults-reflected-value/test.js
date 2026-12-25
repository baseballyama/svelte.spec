import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.hydrate.remove-defaults'],
	description: 'After hydration, the value and checked attributes that the server rendered for bound inputs are removed and the properties are kept; the value attribute stays where the value property reflects it: on a hidden input, and on a checkbox with a value attribute (hydrate only: the requirement is about hydration)',
	kind: 'runtime',
	modes: ['hydrate'],

	async test({ target, assert, tick }) {
		await tick();
		await new Promise((resolve) => setTimeout(resolve, 0));
		const inputs = [...target.querySelectorAll('input')];
		assert.deepEqual(inputs.map((input) => input.value), ['a', 'a', 'a', 'a']);
		assert.deepEqual(inputs.map((input) => input.checked), [false, false, true, true]);
		assert.deepEqual(inputs.map((input) => input.hasAttribute('checked')), [false, false, false, false]);
		assert.deepEqual(inputs.map((input) => input.getAttribute('value')), [null, 'a', 'a', 'a']);
	}
});
