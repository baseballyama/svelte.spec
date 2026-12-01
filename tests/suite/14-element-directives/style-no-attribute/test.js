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
	spec: ["style.no-attribute","style.server"],
	description: "An element with style: directives, without style attribute, has no style attribute when every value is absent",
	kind: 'runtime',
	html: "<p></p><p style=\"color: red;\"></p>",
	test({ target, assert, flushSync }) {
		assert.deepEqual(styles(target, 'p'), [[],["color: red"]]);
		assert.equal(target.querySelector('p').hasAttribute('style'), false);
	},
	testServer({ html, assert }) {
		assert.deepEqual(styles(parse(html), 'p'), [[],["color: red"]]);
	}
});
