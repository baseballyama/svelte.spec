import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ["class.precedence","class.set","class.server"],
	description: "class: directives take precedence over the class attribute, including object and array class values; other classes are kept",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'div'), ["b c d","a b2 c","y z","p r","a"]);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'div'), ["b c d","a b2 c","y z","p r","a"]);
	}
});
