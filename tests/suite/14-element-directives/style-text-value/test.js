import { defineTest } from '#harness';

// the declarations of the inline style of every element matching selector, as sorted 'name: value[ !important]' strings
const styles = (root, selector) =>
	[...root.querySelectorAll(selector)].map((el) =>
		[...el.style]
			.map((name) => `${name}: ${el.style.getPropertyValue(name)}${el.style.getPropertyPriority(name) ? ' !important' : ''}`)
			.sort()
	);
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ["style.text-value"],
	description: "A style: directive value may be a text, an unquoted text, a mix of text and expressions, or empty",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(styles(target, 'p'), [["color: red","height: 20px","left: 0px","width: 10px"]]);
	},
	testServer({ html, assert }) {
		assert.deepEqual(styles(parse(html), 'p'), [["color: red","height: 20px","left: 0px","width: 10px"]]);
	}
});
