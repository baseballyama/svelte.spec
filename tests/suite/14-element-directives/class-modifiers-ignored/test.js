import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ["class.modifiers"],
	description: "Modifiers of a class: directive are ignored",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'div'), ["a"]);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'div'), ["a"]);
	}
});
