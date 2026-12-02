import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.checkbox'],
	description: 'Mutating the bound array of a checkbox group (a state proxy) updates the checked members (from the Svelte test state-bind-group)',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const inputs = [...target.querySelectorAll('input')];
		const [output] = target.querySelectorAll('output');
		assert.deepEqual(inputs.map((i) => i.checked), [false, false, false]);
		button.click();
		flushSync();
		assert.deepEqual(inputs.map((i) => i.checked), [false, true, false]);
		assert.equal(output.textContent, '["2"]');
		inputs[2].click();
		flushSync();
		assert.equal(output.textContent, '["2","3"]');
	}
});
