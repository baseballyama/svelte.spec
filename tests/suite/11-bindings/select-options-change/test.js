import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.options-change'],
	description: 'When the options of a bound select change, the option matching the bound value is selected again; the bound value is not changed',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, tick }) {
		const [select] = target.querySelectorAll('select');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(select.selectedIndex, -1);
		button.click();
		flushSync();
		await tick();
		await new Promise((r) => setTimeout(r, 0));
		assert.equal(select.selectedIndex, 2);
		assert.equal(output.textContent, 'c');
	}
});
