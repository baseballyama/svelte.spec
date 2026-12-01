import { defineTest } from '#harness';

// the declarations of the inline style of every element matching selector, as sorted 'name: value[ !important]' strings
const styles = (root, selector) =>
	[...root.querySelectorAll(selector)].map((el) =>
		[...el.style]
			.map((name) => `${name}: ${el.style.getPropertyValue(name)}${el.style.getPropertyPriority(name) ? ' !important' : ''}`)
			.sort()
	);
const has = (root) => [...root.querySelectorAll('p')].map((el) => el.hasAttribute('style'));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};
const expected_styles = [[], ['color: red'], [], [], []];
const expected_has = [false, true, false, false, false];

export default defineTest({
	spec: ["style.no-attribute","style.server"],
	description: "After mounting, an element with style: directives has no style attribute when it has no declaration, with or without a style attribute",
	kind: 'runtime',
	test({ target, assert }) {
		assert.deepEqual(styles(target, 'p'), expected_styles);
		assert.deepEqual(has(target), expected_has);
	},
	testServer({ html, assert }) {
		const root = parse(html);
		assert.deepEqual(styles(root, 'p'), expected_styles);
		assert.deepEqual(has(root), expected_has);
	}
});
