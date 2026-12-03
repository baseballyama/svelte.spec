import { defineTest } from '#harness';

const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

// color and width of every div
const props = (root) => [...root.querySelectorAll('div')].map((el) => [el.style.getPropertyValue('color'), el.style.getPropertyValue('width')]);

const expected = [
	['green', '1px'],
	['green', '1px'],
	['green', '1px']
];

export default defineTest({
	spec: ['style.precedence', 'style.set'],
	description: 'A semicolon inside a [] or {} block or inside a String with an escaped quote does not end a declaration of the style attribute: the declarations after it are kept, and the directive sets its property',
	kind: 'runtime',
	test({ target, assert }) {
		assert.deepEqual(props(target), expected);
	},
	testServer({ html, assert }) {
		assert.deepEqual(props(parse(html)), expected);
	}
});
