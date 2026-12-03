import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.state", "decl.const-binding"],
	description: "A state declared in a declaration tag can be bound with bind:value",
	kind: "runtime",
	html: "<input /><p>x</p>",
	ssrHtml: "<input value=\"x\" /><p>x</p>",

	test({ target, assert, flushSync, window }) {
		const input = target.querySelector('input');
		input.value = 'yz';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'yz');
	}
});
