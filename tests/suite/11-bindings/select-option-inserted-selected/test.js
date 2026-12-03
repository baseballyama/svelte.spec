import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.options-change'],
	description: 'When an inserted option is selected by the browser (it has the selected attribute), the option that matches the bound value is selected again once the change is observed, and the bound value is not assigned',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [select] = target.querySelectorAll('select');
		const [p] = target.querySelectorAll('p');
		assert.equal(select.value, '2');

		button.click();
		flushSync();
		// the options change is observed no later than the end of the next task
		await new Promise((r) => setTimeout(r, 0));
		assert.equal(select.options.length, 4);
		assert.equal(select.value, '2');
		assert.equal(p.textContent, 'selected: 2');
	}
});
