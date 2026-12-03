import { defineTest } from '#harness';

export default defineTest({
	spec: ['html-tag.only-child'],
	description: 'An update of an HTML tag that is the only child of an element replaces all children of the element, including nodes that were added outside Svelte (ported from runtime-runes/html-tag-contenteditable)',
	kind: 'runtime',
	html: '<div id="editable" contenteditable="true"></div><p id="output"></p>',

	test({ target, assert, flushSync }) {
		const div = target.querySelector('#editable');
		div.textContent = 'hello';
		div.dispatchEvent(new Event('blur'));
		flushSync();
		assert.equal(target.querySelector('#output').textContent, 'hello');
		assert.htmlEqual(div.innerHTML, 'hello');
	}
});
