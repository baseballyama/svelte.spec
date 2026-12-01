import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.default-value', 'bind.value.form-reset'],
	description: '(client and hydrate; server rendering is covered by input-default-value-server) With a nullish bound value, the binding takes the value of the input (from defaultValue); a form reset writes defaultValue back to the binding',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('input');
		const [form] = target.querySelectorAll('form');
		const [output] = target.querySelectorAll('output');
		assert.equal(a.value, 'fallback');
		assert.equal(b.value, 'given');
		assert.equal(output.textContent, 'fallback given');

		b.value = 'typed';
		b.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(output.textContent, 'fallback typed');

		form.reset();
		await Promise.resolve();
		await Promise.resolve();
		flushSync();
		assert.equal(b.value, 'fallback');
		assert.equal(output.textContent, 'fallback fallback');
	}
});
