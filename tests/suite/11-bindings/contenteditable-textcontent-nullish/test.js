import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.content.nullish', 'bind.server.content'],
	description: 'When the bound value is nullish, the binding takes the current content of the element (its children) instead of changing it',
	kind: 'runtime',
	ssrHtml: '<div contenteditable>initial <b>text</b></div><p contenteditable><i>child</i></p><output>|</output>',

	test({ target, assert, mode }) {
		const [div] = target.querySelectorAll('div');
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(div.innerHTML, 'initial <b>text</b>');
		if (mode === 'client') {
			assert.equal(output.textContent, 'initial text|<i>child</i>');
		} else {
			// after hydration the innerHTML read for the p may contain hydration markers (implementation-defined, Annex E)
			const [text, html] = output.textContent.split('|');
			assert.equal(text, 'initial text');
			const template = document.createElement('template');
			template.innerHTML = html;
			assert.htmlEqual(template.innerHTML, '<i>child</i>');
		}
	}
});
