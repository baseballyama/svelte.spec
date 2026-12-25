import { defineTest } from '#harness';

const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};
const read = (root) =>
	[...root.querySelectorAll('p')].map(({ style }) => [style.marginLeft, style.marginTop, style.width]);
const expected = [
	['3px', '3px', '2px'],
	['3px', '1px', '2px']
];

export default defineTest({
	spec: ['style.set', 'style.precedence', 'style.server'],
	description:
		'After mounting and in server rendering, a style: directive for a shorthand property overrides a longhand property of the style attribute, and a directive for a longhand property overrides that part of a shorthand property of the attribute',
	kind: 'runtime',
	test({ target, assert }) {
		assert.deepEqual(read(target), expected);
	},
	testServer({ html, assert }) {
		assert.deepEqual(read(parse(html)), expected);
	}
});
