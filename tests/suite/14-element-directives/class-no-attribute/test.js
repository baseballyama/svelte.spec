import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ["class.no-attribute","class.server"],
	description: "An element with class: directives, without class attribute, has no class attribute when no condition is truthy",
	kind: 'runtime',
	html: "<div></div><div class=\"a\"></div>",
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'div'), ["","a"]);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'div'), ["","a"]);
	}
});
