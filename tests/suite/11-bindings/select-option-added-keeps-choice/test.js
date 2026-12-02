import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.options-change', 'bind.select.change-event'],
	description: 'After the user selected an option, adding options keeps that option selected and the bound value unchanged (from the Svelte test select-option-added)',
	kind: 'runtime',

	async test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [select] = target.querySelectorAll('select');
		const [p] = target.querySelectorAll('p');
		select.focus();
		select.value = '2';
		select.dispatchEvent(new window.Event('change', { bubbles: true }));
		flushSync();
		assert.equal(select.selectedOptions[0].textContent, '2');
		assert.equal(p.textContent, 'selected: 2');
		button.click();
		flushSync();
		await new Promise((r) => setTimeout(r, 0));
		assert.equal(select.options.length, 4);
		assert.equal(select.selectedOptions[0].textContent, '2');
		assert.equal(p.textContent, 'selected: 2');
	}
});
