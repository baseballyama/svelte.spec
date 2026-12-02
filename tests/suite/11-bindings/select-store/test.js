import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.store', 'bind.server.select', 'bind.select.change-event'],
	description: 'A select bound to a store subscription selects the store value, also on the server, and a change sets the store (legacy mode; from the Svelte test server-side-rendering/select-value-bind-store)',
	kind: 'runtime',
	compileOptions: { runes: false },
	ssrHtml: '<select><option value="">--Please choose an option--</option><option value="dog" selected>Dog</option><option value="cat">Cat</option></select><output>dog</output>',

	test({ target, assert, flushSync }) {
		const [select] = target.querySelectorAll('select');
		const [output] = target.querySelectorAll('output');
		assert.equal(select.value, 'dog');
		select.value = 'cat';
		select.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, 'cat');
	}
});
