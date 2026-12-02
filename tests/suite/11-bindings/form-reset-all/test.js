import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.form-reset', 'bind.checked.form-reset', 'bind.group.form-reset', 'bind.select.form-reset', 'bind.hydrate.remove-defaults'],
	description: 'A form reset assigns the default values to every binding of the form: the empty String, false, null, an empty array, and the option with the selected attribute or else the first option (from the Svelte test bindings-form-reset)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync }) {
		const [p] = target.querySelectorAll('p');
		assert.equal(p.textContent, '{"text":"text","checkbox":true,"radio":"a","boxes":["a"],"select":"b"}');
		target.querySelector('button').click();
		await Promise.resolve();
		flushSync();
		assert.equal(p.textContent, '{"text":"","checkbox":false,"radio":null,"boxes":[],"select":"a"}');
	}
});
