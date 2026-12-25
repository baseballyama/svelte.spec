import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

const expected = ["0 x","0","0 x","false"];

export default defineTest({
	spec: ["class.spread","class.server"],
	description: "On an element with spread attributes, a class value 0 or false stays in the class list when the element has a class: directive, as without a spread attribute or without the directive",
	kind: 'runtime',
	test({ target, assert }) {
		assert.deepEqual(classes(target, 'p'), expected);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'p'), expected);
	}
});
