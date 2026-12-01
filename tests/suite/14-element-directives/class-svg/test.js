import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ["class.svg"],
	description: "class: directives work on SVG elements",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'circle'), ["base on"]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(classes(target, 'circle'), ['base off']);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'circle'), ["base on"]);
	}
});
