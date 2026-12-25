import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

const expected = ["0","0 x","false"];

export default defineTest({
	spec: ["class.svelte-element","class.server"],
	description: "On svelte:element, a class value 0 or false stays in the class list when the element has a class: directive",
	kind: 'runtime',
	test({ target, assert }) {
		assert.deepEqual(classes(target, 'p'), expected);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'p'), expected);
	}
});
