import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.focused-deferred', 'bind.select.single'],
	description: 'The selection of a focused select is updated when its bound value is changed by other code, before and after the user changed it (client and hydrate: focus is a client behavior)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [select] = target.querySelectorAll('select');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		select.focus();
		assert.equal(window.document.activeElement, select);

		button.click();
		flushSync();
		assert.equal(select.value, 'c');

		select.value = 'b';
		select.dispatchEvent(new window.Event('change', { bubbles: true }));
		flushSync();
		assert.equal(output.textContent, 'b');
		assert.equal(window.document.activeElement, select);

		button.click();
		flushSync();
		assert.equal(select.value, 'c');
		assert.equal(output.textContent, 'c');
	}
});
