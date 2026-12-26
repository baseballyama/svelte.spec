import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.options-change'],
	description: 'When the value attribute of an option changes to the bound value, the option is selected and the bound value is not assigned',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync }) {
		const [select] = target.querySelectorAll('select');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(select.selectedIndex, -1);
		button.click();
		flushSync();
		await new Promise((r) => setTimeout(r, 0));
		assert.equal(select.selectedIndex, 0);
		assert.equal(output.textContent, 'b');
	}
});
