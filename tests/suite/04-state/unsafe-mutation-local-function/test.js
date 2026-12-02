import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.unsafe-mutation.local", "state.unsafe-mutation.effect-ok"],
	description: "State created by a function called from a derived belongs to that derived; an effect may later write it (port of runtime-runes/proxy-set-with-parent; the server runs no effects)",
	kind: 'runtime',
	html: '<input><p>Bar</p>',
	ssrHtml: '<input value="Example"><p>Example</p>',

	test({ target, assert, flushSync }) {
		const input = target.querySelector('input');
		input.value = 'New';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(target.querySelector('p').textContent, 'Bar');
	}
});
