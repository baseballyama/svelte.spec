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
	spec: ["style.set"],
	description: "A style: directive sets its property to the value converted to a String",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(styles(target, 'p'), [["color: green","opacity: 0.25","z-index: 3"]]);
	},
	testServer({ html, assert }) {
		assert.deepEqual(styles(parse(html), 'p'), [["color: green","opacity: 0.25","z-index: 3"]]);
	}
});
