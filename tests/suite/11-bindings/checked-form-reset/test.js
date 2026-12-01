import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.checked.form-reset'],
	description: 'A form reset writes defaultChecked back to bind:checked',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('input');
		const [form] = target.querySelectorAll('form');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, 'false false');
		b.checked = true;
		b.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, 'false true');

		form.reset();
		await Promise.resolve();
		await Promise.resolve();
		flushSync();
		assert.equal(output.textContent, 'true false');
	}
});
