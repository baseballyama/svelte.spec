import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.form-reset.canceled'],
	description: 'When the reset event is canceled, the reset handlers of bindings do not run and the bound values are unchanged (no server mode: form reset is client-only)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync }) {
		const [input, checkbox] = target.querySelectorAll('input');
		const [form] = target.querySelectorAll('form');
		const [output] = target.querySelectorAll('output');

		input.value = 'typed';
		input.dispatchEvent(new window.Event('input'));
		checkbox.checked = false;
		checkbox.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, 'typed false');

		form.reset();
		await Promise.resolve();
		await Promise.resolve();
		flushSync();
		assert.equal(input.value, 'typed');
		assert.equal(checkbox.checked, false);
		assert.equal(output.textContent, 'typed false');
	}
});
