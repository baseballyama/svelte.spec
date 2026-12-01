import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ["class.svelte-element"],
	description: "class: directives apply to the element rendered by svelte:element, with or without a class attribute, also after the tag changes",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const [toggle, tag] = target.querySelectorAll('button');
		assert.deepEqual(classes(target, 'div'), ['on', 'on']);
		toggle.click();
		flushSync();
		assert.deepEqual(classes(target, 'div'), ['x', '']);
		tag.click();
		flushSync();
		assert.deepEqual(classes(target, 'span'), ['x', '']);
		toggle.click();
		flushSync();
		assert.deepEqual(classes(target, 'span'), ['on', 'on']);
		assert.equal(target.querySelectorAll('span')[1].title, 't');
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'div'), ['on', 'on']);
	}
});
