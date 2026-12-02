import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.override.binding"],
	description: "A numeric binding to a derived overrides it until its dependency changes again (ported from runtime-runes/writable-derived)",
	kind: "runtime",
	html: "<input type=\"range\"><input type=\"range\"><p>0 * 2 = 0</p>",
	ssrHtml: "<input type=\"range\" value=\"0\"><input type=\"range\" value=\"0\"><p>0 * 2 = 0</p>",
	test({ assert, target, window, flushSync }) {
		const [input1, input2] = target.querySelectorAll('input');
		const [p] = target.querySelectorAll('p');
		input1.value = '10';
		input1.dispatchEvent(new window.Event('input', { bubbles: true }));
		flushSync();
		assert.htmlEqual(p.innerHTML, '10 * 2 = 20');
		input2.value = '99';
		input2.dispatchEvent(new window.Event('input', { bubbles: true }));
		flushSync();
		assert.htmlEqual(p.innerHTML, '10 * 2 = 99');
		input1.value = '20';
		input1.dispatchEvent(new window.Event('input', { bubbles: true }));
		flushSync();
		assert.htmlEqual(p.innerHTML, '20 * 2 = 40');
	}
});
