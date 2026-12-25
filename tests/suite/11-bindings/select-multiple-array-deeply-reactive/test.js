import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.multiple', 'state.decl.write'],
	description: 'The array that a multiple select binding assigns to a $state variable is stored as a state proxy, like any other array assigned to it, so a later push updates the readers and the selection',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, target, flushSync, window }) {
		const [select] = target.querySelectorAll('select');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');

		select.options[0].selected = true;
		select.dispatchEvent(new window.Event('change', { bubbles: true }));
		flushSync();
		assert.equal(output.textContent, 'a');

		button.click();
		flushSync();
		assert.equal(output.textContent, 'a, b');
		assert.equal(select.options[1].selected, true);
	}
});
