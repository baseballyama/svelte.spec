import { defineTest } from '#harness';

const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

// the custom property, color and width of every div
const props = (root) =>
	[...root.querySelectorAll('div')].map((el, i) => [
		el.style.getPropertyValue(i === 0 ? '--x' : '--u').trim(),
		el.style.getPropertyValue('color'),
		el.style.getPropertyValue('width')
	]);

const expected = [
	['"/* a */"', 'green', '1px'],
	['url(a/*b*/c)', 'green', '1px']
];

export default defineTest({
	spec: ['style.precedence', 'style.set'],
	description: 'A comment delimiter inside a String or a url token of the style attribute is not a comment: with a style: directive, the declaration keeps its value',
	kind: 'runtime',
	test({ target, assert }) {
		assert.deepEqual(props(target), expected);
	},
	testServer({ html, assert }) {
		assert.deepEqual(props(parse(html)), expected);
	}
});
