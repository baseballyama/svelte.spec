import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.content.children-static'],
	description: 'Text of expression tags inside an element with a content binding and a valueless or "true" contenteditable attribute is not updated; attributes and blocks inside it are',
	kind: 'runtime',
	ssrHtml: '<div contenteditable="">count is <b title="0">0</b></div><div contenteditable="true">count is 0</div><button>+</button><output>|</output>',

	test({ target, assert, flushSync, mode }) {
		const [a, b] = target.querySelectorAll('div');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(a.innerHTML, 'count is <b title="0">0</b>');
		assert.htmlEqual(b.innerHTML, 'count is 0');
		if (mode === 'client') {
			assert.equal(output.textContent, 'count is 0|count is 0');
		} else {
			// after hydration the innerHTML read for b may contain hydration markers (implementation-defined, Annex E)
			const [text, html] = output.textContent.split('|');
			assert.equal(text, 'count is 0');
			const template = document.createElement('template');
			template.innerHTML = html;
			assert.equal(template.content.textContent, 'count is 0');
			assert.equal(template.content.children.length, 0);
		}

		button.click();
		flushSync();
		assert.htmlEqual(a.innerHTML, 'count is <b title="1">0</b><i>1</i>');
		assert.htmlEqual(b.innerHTML, 'count is 0');

		button.click();
		flushSync();
		assert.htmlEqual(a.innerHTML, 'count is <b title="2">0</b><i>1</i>');
		assert.htmlEqual(b.innerHTML, 'count is 0');
	}
});
