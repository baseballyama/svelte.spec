import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.default-value', 'bind.select.form-reset'],
	description: 'For a multiple select, a non-nullish bound value takes precedence over defaultValue at mount, and a form reset assigns the array of the option values that defaultValue selected (client and hydrate: form reset is a client behavior)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync }) {
		const [form] = target.querySelectorAll('form');
		const [select] = target.querySelectorAll('select');
		const [output] = target.querySelectorAll('output');
		const selected = () => [...select.options].filter((o) => o.selected).map((o) => o.value);
		assert.deepEqual(selected(), ['a']);
		assert.equal(output.textContent, '["a"]');
		form.reset();
		await Promise.resolve();
		await Promise.resolve();
		flushSync();
		assert.equal(output.textContent, '["b","c"]');
		assert.deepEqual(selected(), ['b', 'c']);
	}
});
