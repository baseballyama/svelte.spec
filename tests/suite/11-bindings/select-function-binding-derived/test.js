import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.function', 'bind.select.single', 'bind.server.function', 'bind.server.select'],
	description: 'A function binding on a select reads the getter (here a derived) for the selection on the client and the server, and calls the setter on change (from the Svelte test select-function-binding-derived)',
	kind: 'runtime',
	ssrHtml: '<select><option value="a">a</option><option value="b" selected>b</option></select><button>source</button><output>b</output>',

	test({ target, assert, flushSync }) {
		const [select] = target.querySelectorAll('select');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(select.value, 'b');
		select.value = 'a';
		select.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, 'a');
		select.value = 'b';
		select.dispatchEvent(new window.Event('change'));
		flushSync();
		button.click();
		flushSync();
		assert.equal(select.value, 'a');
		assert.equal(output.textContent, 'a');
	}
});
