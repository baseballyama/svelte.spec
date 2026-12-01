import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ["class.shorthand"],
	description: "A shorthand class: directive whose name is a store subscription toggles the class $name according to the store value",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'p'), ['$active']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(classes(target, 'p'), ['']);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'p'), ['$active']);
	}
});
