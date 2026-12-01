import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.content.children-static'],
	description: 'Text of expression tags inside an element with a content binding and a valueless or "true" contenteditable attribute is not updated; attributes and blocks inside it are',
	kind: 'runtime',
	html: '<div contenteditable="">count is <b title="0">0</b></div><div contenteditable="true">count is 0</div><button>+</button><output>count is 0|count is 0</output>',
	ssrHtml: '<div contenteditable="">count is <b title="0">0</b></div><div contenteditable="true">count is 0</div><button>+</button><output>|</output>',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('div');
		const [button] = target.querySelectorAll('button');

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
