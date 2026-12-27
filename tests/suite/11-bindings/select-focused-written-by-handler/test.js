import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.focused-deferred', 'bind.select.single'],
	description:
		'When a change handler assigns another value after the binding of a focused select has assigned the chosen one, in the same batch, the select shows the value of the handler (client and hydrate: focus is a client behavior)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, tick }) {
		const select = target.querySelector('select');
		select.focus();
		assert.equal(document.activeElement, select);
		select.value = 'b';
		select.dispatchEvent(new window.Event('change', { bubbles: true }));
		await tick();
		await tick();
		assert.equal(target.querySelector('output').textContent, 'a');
		assert.equal(select.value, 'a');
	}
});
