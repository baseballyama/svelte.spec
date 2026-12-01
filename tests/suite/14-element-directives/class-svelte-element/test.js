import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ["class.svelte-element"],
	description: "class: directives apply to the element rendered by svelte:element",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'div'), ["on"]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(classes(target, 'div'), ['x']);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'div'), ["on"]);
	}
});
