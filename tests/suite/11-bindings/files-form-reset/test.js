import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.files.form-reset'],
	description: 'On a form reset, bind:files assigns the files property of the input (client and hydrate: form reset is a client behavior; after hydration the bound value is already the FileList of the input, by bind.hydrate.files)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, mode }) {
		const [form] = target.querySelectorAll('form');
		const [input] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		// after hydration the binding has already taken the (empty) FileList of the input (bind.hydrate.files)
		assert.equal(output.textContent, mode === 'client' ? 'undefined' : '0');
		form.reset();
		await Promise.resolve();
		await Promise.resolve();
		flushSync();
		assert.equal(output.textContent, String(input.files?.length));
		assert.equal(output.textContent, '0');
	}
});
