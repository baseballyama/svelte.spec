import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.checkbox', 'state.decl.write'],
	description: 'The array that a checkbox group binding assigns to a $state variable is stored as a state proxy, like any other array assigned to it, so a later push updates the readers',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, target, flushSync }) {
		const [input] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');

		button.click();
		flushSync();
		assert.equal(output.textContent, 'b');

		input.click();
		flushSync();
		assert.equal(output.textContent, 'a');

		button.click();
		flushSync();
		assert.equal(output.textContent, 'a, b');
	}
});
