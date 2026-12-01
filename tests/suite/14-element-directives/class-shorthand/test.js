import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ["class.shorthand"],
	description: "class:name is equivalent to class:name={name}",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'div'), ["big"]);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'div'), ["big"]);
	}
});
