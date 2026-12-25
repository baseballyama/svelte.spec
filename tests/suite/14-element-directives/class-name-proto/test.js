import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

const expected = ["__proto__ q","q","__proto__ q"];

export default defineTest({
	spec: ["class.name.verbatim","class.truthy","class.server"],
	description: "A class: directive adds and removes the class __proto__ like any other class name",
	kind: 'runtime',
	test({ target, assert }) {
		assert.deepEqual(classes(target, 'p'), expected);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'p'), expected);
	}
});
